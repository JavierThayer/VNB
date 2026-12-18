;;; library.scm -- theory management
;;;
;;; A THEORY consists of:
;;;   - a name
;;;   - a list of axioms (named formulas)
;;;   - a set of installed theorems (proved facts, with their macetes)
;;;   - a set of defined constants
;;;
;;; The base theory contains the VNB set-theory axioms.

(define-record-type <library>
  (%make-library name)
  library?
  (name        library-name)
  (axioms      library-axioms       set-library-axioms!)
  (theorems    library-theorems     set-library-theorems!)
  (constants   library-constants    set-library-constants!)
  (definitions library-definitions  set-library-definitions!))

(define (make-library name)
  (let ((th (%make-library name)))
    (set-library-axioms!       th '())
    (set-library-theorems!     th (make-equal-hash-table))
    (set-library-constants!    th (make-equal-hash-table))
    (set-library-definitions!  th '())
    th))

(define (log-library! th)
  (let ((as (library-axioms th)) (ds (library-definitions th)))
    (log-undo! (lambda () (set-library-axioms! th as) (set-library-definitions! th ds)))))

;;; THERE IS ONE THEORY (the user's decision; the "little theories" of IMPS were dropped).
;;; The procedures below still ACCEPT a theory as their first argument, because several hundred
;;; call sites in the library pass `*library*'; but the argument is OPTIONAL and new code
;;; omits it:
;;;     (add-axiom! 'name formula)      =  (add-axiom! *library* 'name formula)
;;; `library--args' normalises the two spellings.  WHO names the caller in the error message, N is
;;; the number of arguments AFTER the theory.
(define (library--args who args n)
  (cond ((and (pair? args) (library? (car args)) (= (length args) (+ n 1))) args)
        ((= (length args) n) (cons *library* args))
        (else (error (string-append (symbol->string who)
                                    ": wrong arguments (the theory argument is optional)")
                     args))))

(define (add-axiom! . args)
  (let* ((a (library--args 'add-axiom! args 2))
         (th (car a)) (name (cadr a)) (formula (caddr a)))
    (refuse-ill-formed! name formula)
    (log-library! th)
    (set-library-axioms! th (cons (cons name formula) (library-axioms th)))
    (install-theorem! name formula)  ; axioms are usable as theorems
    name))

;;; add-theorem! records NAME : FORMULA among the theory's theorems and installs it
;;; with the provenance CURRENTLY IN FORCE -- by default `asserted', which is debt and shows on
;;; every bill that reaches it.  It does NOT stamp `proven'.
;;;
;;; Until 2026-09-20 it did: the body bound *current-provenance* to `proven' itself, so
;;;     (add-theorem! *library* 'anything '<any formula>)
;;; installed ANY formula as a proven theorem billing `modulo 0', with no deduction graph behind
;;; it -- and the manual presented exactly that call as "the way to add a new theorem".  It also
;;; overrode the `asserted' that cmd-qed binds for a keep-going HOLE, so holes were stamped
;;; proven.  The one place entitled to say `proven' is cmd-qed (proof-commands.scm), which says
;;; it only after checking that the root sequent is grounded.
(define (add-theorem! . args)
  (let* ((a (library--args 'add-theorem! args 2))
         (th (car a)) (name (cadr a)) (formula (caddr a)))
    (refuse-ill-formed! name formula)
    (table-set! (library-theorems th) name formula)
    (install-theorem! name formula)
    name))

;;; Add a result to the Proof Support Set.  Logically treated the same as
;;; an axiom or theorem (installs a macete, usable as an assumption), but
;;; tagged in *support-theorem-names* so (catalog) lists it under its own
;;; section.  Use for results we believe are provable but choose not to
;;; mechanize -- classical theorems, large constructions, etc.
(define (add-support! . args)
  (let* ((a (library--args 'add-support! args 2))
         (th (car a)) (name (cadr a)) (formula (caddr a)))
    (refuse-ill-formed! name formula)
    (table-set! (library-theorems th) name formula)
    (install-theorem! name formula)
    (register-support-theorem! name)
    name))

;;; User-facing: (support 'NAME 'formula) records a result in the current
;;; theory's Proof Support Set.  `add-to-pss' is the same operation under the
;;; plain-English name -- (support ...) literally means "add NAME to the PSS".
(define (support name formula)
  (add-support! *library* name formula))
(define add-to-pss support)

;;; User-facing: (warrant! 'NAME 'kind "informal justification text")
;;; records the grounds on which NAME is accepted (see *warrant-kinds* in
;;; macetes.scm).  Independent of how NAME was installed -- attaches to
;;; axioms, PSS entries, or proven theorems alike.  Place the call right
;;; after the statement it warrants.
(define (warrant! name kind text)
  (register-warrant! name kind text))

;;; User-facing: (gloss! 'NAME "plain-English rendition of the statement")
;;; records what the formula SAYS in words -- for the deeply-nested supports
;;; whose s-expression does not read at a glance.  Orthogonal to warrant!
;;; (which records WHY we accept it); rendered by write-pss-md under the
;;; statement.  Place right after the statement, like warrant!.
(define (gloss! name text)
  (register-gloss! name text))

;;; User-facing: (cite-book! 'KEY "Name" "Title" "Edition" "/path/to.pdf")
;;; registers a source a `reference' warrant may cite by KEY.  Only KEY and
;;; Name are required; Title/Edition/PDF may be omitted or "".  Thereafter
;;;   (warrant! 'thm 'reference '(KEY "Prop. II.2.1"))       ; human citation
;;;   (warrant! 'thm 'reference '(KEY "Prop. II.2.1" 87))    ; + PDF page anchor
;;; The inline citation renders "Name, Title, Prop. II.2.1" (edition-stable);
;;; the page is kept as a separate machine anchor, not shown in the human text.
(define (cite-book! key name #!optional title edition pdf-path)
  (register-book! key name
                  (if (default-object? title) #f title)
                  (if (default-object? edition) #f edition)
                  (if (default-object? pdf-path) #f pdf-path)))

;;; User-facing: (rests-on 'R '(A B)) declares that the ASSERTED theorem R's
;;; cited (textbook) proof rests on base theorems A, B.  These become edges the
;;; cycle checker walks, so the reference base is verified acyclic and a proof
;;; built on it cannot be circular.  Asserted metadata: the machine enforces the
;;; declared order is a DAG, it does not verify the dependency claim.  Place
;;; after the warrant!, like gloss!.  See the REST-ON GRAPH block in macetes.scm.
(define (rests-on name deps)
  (register-rests-on! name deps))

;;; User-facing: (topic! 'NAME 'category) files NAME under one of the PSS
;;; categories (*pss-topic-order* in macetes.scm).  The category is also the
;;; INTAKE DISCIPLINE for new entries: when a proof is blocked and you assert a
;;; fact instead of grinding, the category says WHAT KIND of fact it is and why
;;; grinding is not worth it.  Place right after the statement, like warrant!;
;;; new supports SHOULD carry one (load.scm soft-nudges the uncategorised count).
(define (topic! name cat)
  (register-topic! name cat))

(define (library-get-theorem . args)
  (let* ((a (library--args 'library-get-theorem args 1))
         (th (car a)) (name (cadr a)))
    (hash-table-ref/default (library-theorems th) name #f)))

(define (add-constant! . args)
  (let* ((a (library--args 'add-constant! args 2))
         (th (car a)) (name (cadr a)) (definition (caddr a)))
    (table-set! (library-constants th) name definition)
    name))

;;; Add a defined constant with characterizing axioms.
;;; char-axioms is a list of (axiom-name . formula) pairs.
;;; The axioms are installed as usable theorems but recorded under
;;; 'definitions', not 'axioms', so the distinction is preserved.
(define (add-definition! . args)
  (let* ((a (library--args 'add-definition! args 2))
         (th (car a)) (const-name (cadr a)) (char-axioms (caddr a)))
    (library--add-definition! th const-name char-axioms #f)))

;;; A DEFINED CONSTANT DENOTES (2026-12-15, the user's decision).  `pi--defined?' takes every
;;; atom as defined, so `weirdo == recip(0)' gave FALSITY.  The shapes:
;;;   c = t , c == t                   t must denote;
;;;   forall x.. [H =>] c(x..) == t     nothing is owed: where t denotes nothing, c(x..) does not;
;;;   forall x.. [H =>] c(x..) iff p    nothing is owed: a predicate;
;;;   forall x.. [H =>] c(x..) = t      t must denote wherever H holds;
;;;   anything else, or several axioms  something must satisfy them all.
;;; What is owed is settled by `pi--defined?', or by an installed theorem that the command
;;;   (definition-witness! 'c 'THEOREM)
;;; cites before the definition:  t = t  or  t in X  for a t that is owed (under the same
;;; universals and hypotheses), or  forsome c. ax1 and (ax2 and ...)  for the last shape.
;;; The two recursion commands owe nothing here: the recursion theorem is their licence.
;;;
;;; A definition that owes is refused, in a session and during the load.
(define *definition-witnesses* (make-strong-eqv-hash-table))     ; constant -> theorem

;;; (definition-witness! 'c 'THEOREM), before (def-constant 'c ...).  THEOREM must be installed and
;;; proven with nothing owed, and state what the definition of c owes:  t = t  or  t in X  for an
;;; equation c = t ,  forsome x. p(x)  for a property p (several properties: p1 and (p2 and ...),
;;; in the order of the definition).  The bound x must not be spelled c.  That is tested when c
;;; is defined, not here.
;;; A recursion may need several (base, step, limit): (definition-witness! 'F 'THM1 'THM2 ...).
(define (definition-witness! const-name . theorems)
  (for-each (lambda (thm)
              (if (not (installed-statement thm)) (error "definition-witness!: no such theorem:" thm)))
            theorems)
  (table-set! *definition-witnesses* const-name theorems)
  theorems)

;;; The statement of THM if it is an axiom of the kernel, or proven with nothing owed; else #f.
;;; A theorem installed from its certificate (provenance `certified') counts as proven, as it
;;; does for the kernel's definedness test: its bill is recomputed from the recorded citations,
;;; and the record is refused unless every theorem and definition it names is installed here
;;; with the recorded statement.  So a proof that used the definition the theorem is cited for
;;; has no valid record before that definition exists.  Its own file proves it, in an exam.
(define (proven-statement thm)
  (and (or (eq? (provenance-of thm) 'primitive)
           (and (memq (provenance-of thm) '(proven certified)) (null? (debt-of thm))))
       (installed-statement thm)))

;;; F is OWED, or OWED with hypotheses left out.
(define (statement-covers? f owed)
  (define (is? h e) (and (pair? e) (eq? (car e) h) (= (length e) 3)))
  (or (alpha-equiv? f owed)
      (and (is? 'IMPLIES owed)
           (or (and (is? 'IMPLIES f) (alpha-equiv? (cadr f) (cadr owed))
                    (statement-covers? (caddr f) (caddr owed)))
               (statement-covers? f (caddr owed))))
      (and (is? 'FORALL owed) (is? 'FORALL f)
           (not (memq (cadr owed) (free-vars f)))
           (statement-covers? (subst-free (cadr f) (cadr owed) (caddr f)) (caddr owed)))))

;;; -----------------------------------------------------------------------
;;; A RECURSION GIVES SETS (2026-12-15, the user's decision).  The recursion theorem of NBG is
;;; about steps whose values are sets.  A step through proper classes asserts more than NBG
;;; proves (a truth definition for the universe has that shape).  So the two recursion commands
;;; ask, for the step S(n, v) -- v the recursive value F(p.., n) -- and for the limit L(l):
;;;
;;;   forall p.. g n.  n in NN   =>  S' = S'  =>  S' in SET        (ORD for NN in the other command)
;;;   forall p.. g l.  LIMIT-ORD(l)  =>  L' = L'  =>  L' in SET
;;;
;;; S' being S with v replaced by g(n), and every call F(p.., c) by g(c); g is left out when it
;;; does not occur.  g is any class: g(n) is a set or denotes nothing, which is exactly what is
;;; known of the recursive value.  (With `v in SET' as the hypothesis instead, a step that asks
;;; whether its value is a set could start from an undefined one and run through classes.)
;;; The base B must satisfy  forall p..  B = B => B in SET;  or, for NN and a step that uses v
;;; alone, the step must give a set or nothing at every v, proper classes included:
;;;   forall p.. n v.  n in NN => S = S => S in SET       (beside the theorem with g(n), which
;;; covers a value that denotes nothing).  Then stage 0 may be a class (a bare parameter), and
;;; no later stage is.  The ordinal command has no such way: its limits collect stage 0.
;;; Each is settled by `pi--value-may-be-class?' answering no, or by a theorem cited before:
;;;   (definition-witness! 'F 'THM ...);  a theorem that omits hypotheses will do.
;;;
;;; THE EXCEPTIONS.  Seven recursions of the library give a class when a PARAMETER is a proper
;;; class.  They are accepted by name and by the text of their equations (md5); no command adds
;;; to the list, and every load prints it.
(define (recursion-exceptions)            ; no variable holds it (2026-12-16)
  '((MSG-STAGE     "fa006324774f335ceb77936d2068a8f5")
    (IDEAL-STAGE   "ad2292aa447ad85e7a9f76830647fffe")
    (NTH-DERIV-ON  "f1963301a9cce8ce19061afa047e0ba0")
    (PARTIAL-ITER  "32716474ecde80a93bd2a79ce5452f43")
    (MI-DERIV-UPTO "d582414611c6e49eb36e3a6b2a2c8776")
    (ITER-PARTIAL  "d037091557b7f1629d2d27df2d808c25")
    (CK-FNS        "81ad516785ae195aee3858fea2442e2e")))

(define (recursion-text-hash axioms)
  (let ((bytes (md5-string (write-to-string axioms))))
    (let loop ((i (- (bytevector-length bytes) 1)) (out ""))
      (if (< i 0) out
          (let ((b (bytevector-u8-ref bytes i)))
            (loop (- i 1) (string-append (if (< b 16) "0" "") (number->string b 16) out)))))))

(define (recursion-exception? name axioms)
  (let ((e (assq name (recursion-exceptions))))
    (and e (string=? (cadr e) (recursion-text-hash axioms)))))

(define (recursion-exceptions-report)
  (let ((in (filter (lambda (e) (let ((d (assq (car e) (library-definitions *library*))))
                                  (and d (recursion-exception? (car e) (cdr d)))))
                    (recursion-exceptions))))
    (display ";; recursions accepted without proof that they give sets, when a parameter is a proper class (")
    (display (length in)) (display "):")
    (for-each (lambda (e) (display " ") (display (car e))) in)
    (newline)))

;;; THE MARKS THAT COST NOTHING (2026-12-16).  A bill does not name a statement marked `primitive',
;;; `definitional', `proven' or `certified'.  So the mark is not a word that a file may write: it is
;;; given only to a statement that has a LICENCE, for this name and this formula, from
;;;   check-definition! or def-operator        a definition that was checked;
;;;   structures.scm                           a slot of an instance, a companion of a typed view;
;;;   cmd-qed, install-from-certificate!       a proof, a certificate;
;;;   or the list below, by name and by the text of the statement (md5), up to the bound names.
;;; The -rev companion of a licensed statement is licensed when it is the statement turned round.
;;; The list is a constant of the procedure: no variable holds it, no command adds to it, and every
;;; load prints it.  What Scheme cannot prevent is a file that redefines the procedure itself.
(define *mark-licences* (make-equal-hash-table))         ; name -> (kind . formula), ... . #f : a rewrite rule, no statement

(define (license-mark! name kind formula) (table-set! *mark-licences* name (cons kind formula)))

(define (mark-licensed? name kind)
  (let ((f (hash-table-ref/default *theorem-table* name #f))
        (l (hash-table-ref/default *mark-licences* name #f))
        (s (hash-table-ref/default *rev-companion-source* name #f)))
    (or (and l (eq? (car l) kind) (or (not f) (and (cdr l) (alpha-equiv? (cdr l) f))))
        (and s f (eq? (provenance-of s) kind)
             (let ((turned (flip-symmetric-core-in-formula (hash-table-ref/default *theorem-table* s #f))))
               (and turned (alpha-equiv? turned f))))
        (listed-mark? name kind f))))

(define (refuse-unlicensed-mark! name kind)
  (if (and (memq kind '(primitive definitional proven certified)) (not (mark-licensed? name kind)))
      (error (string-append "`" (write-to-string name) "' cannot be marked `" (symbol->string kind) "'.  No bill names a"
                            " statement with that mark, so it is given only by the commands that check a definition or"
                            " a proof.  Define the notion (def-constant, def-predicate, def-functoid, def-operator,"
                            " declare-structure), prove the statement, or assert it with `support'."))))

;;; F is the statement, or #f for a rewrite rule without one ; NAME #f: print the list.
;;; The text of a statement for that list: canonical, the mark of a bound place written as a string
;;; (an uninterned symbol prints with a number that differs from one load to the next).
(define (mark-text-hash f)
  (recursion-text-hash
    (let plain ((e (formula-canon f)))
      (cond ((eq? e %canon-binder) "binder") ((eq? e %canon-bound) "bound") ((pair? e) (cons (plain (car e)) (plain (cdr e)))) (else e)))))

(define (definition-text-hash axioms)      ; up to bound names
  (recursion-text-hash (map (lambda (ax) (list (car ax) (mark-text-hash (cdr ax)))) axioms)))

(define (listed-mark? name kind f)
  (let ((table '(
        ;; statements written with add-axiom! under a `definitional' mark, in library files.  TEMPORARY:
        ;; each is to become a definition, a theorem or an asserted statement (the user's decision).
        ;; the primitive axioms: the base library, theorem-library/axioms, number-systems, and
        ;; those the user accepted one by one in other files
        (tuple-equality primitive "0f76a43b3a0a83f72c20ae2c827aa51d")
        (tuple-tabulation primitive "26a4f352dc3597ffd87f13e52c47b688")
        (app-graph primitive "76143c9341fe2d490c4cb224db9bf0b3")
        (burali-forti primitive "7969d0012ec456ded723b11f646f9608")
        (cartesian-decompose primitive "-")
        (cartesian-set-iff primitive "9224e5c051650145cdd458150f53f8ff")
        (cc-add-assoc primitive "08a0f89a55a0db7847a7928b74554a7f")
        (cc-add-closed primitive "da908573ad1f4c9214ee25ef3b73ed35")
        (cc-add-comm primitive "3b99abd5a206d0cb5ba4ad5928d92807")
        (cc-add-zero primitive "7f9c2e5a16725c6beed8ed8784ff964d")
        (cc-conjugate-add primitive "b70cc6676196abfbeb9de52ec75459ec")
        (cc-conjugate-closed primitive "09789f1c6b2bb403368bd1777e935219")
        (cc-conjugate-fixes-rr primitive "a2ff2a24b82afe75d3cf542f27cf4c39")
        (cc-conjugate-i primitive "e5ee322a7145c120cd32baa81c1dfa0c")
        (cc-conjugate-involution primitive "c90fcfce22abf1a3aaf22893adebfad5")
        (cc-conjugate-mul primitive "213ac8daec813c952956ae750ad8f024")
        (cc-distributive primitive "67a7f67261f5aa233d47df843b22fc08")
        (cc-generated-by-rr primitive "c330e4b4281290816fa6cf3c11841e5d")
        (cc-i-in primitive "3b00a0c76e5cbe7393285f9954b0d102")
        (cc-i-squared primitive "58c3b98cb2c43b16dad247a86a0f84e0")
        (cc-inf-in-set primitive "d028082ce2efafedc3fa7e8247cd6680")
        (cc-inf-not-in-cc primitive "fe9c97ac5cc63a61af6cc6922a4b4f41")
        (cc-is-set primitive "9479fd1eb80c0948fd0679e53f70a4ca")
        (cc-mul-assoc primitive "5289d4e9f8f2be4ae7c28ba44555d42c")
        (cc-mul-closed primitive "193ff1ceb2f822fdc9e29c043ab2269f")
        (cc-mul-comm primitive "13778b7d8e7260c560b549251b58b7b0")
        (cc-neg-closed primitive "d4eb310d6cc8d8de5335791086adbd94")
        (cc-neg-inverse primitive "fcea7f810650d25d6b945678f1102720")
        (cc-one-in primitive "e1b9e9600e4ffd5133e5b0f15e1df978")
        (cc-one-mul primitive "ded606c5dce3d1eea5ba2bf622fbaa9e")
        (cc-recip-closed primitive "a0b7141259e1daf671fd995fbd85089a")
        (cc-recip-inverse primitive "a1034062879865daf83bff2474b3f81f")
        (cc-self-conj-nonneg primitive "a50b7b318fdf1bf2c1aa4ae623135d52")
        (cc-self-conj-real primitive "23ae90d0fe0110d7016f4ba7f15c5cff")
        (cc-zero-in primitive "ef77dd78d6b3bf963270d03f95b8a335")
        (choice-axiom primitive "57e096183eb71e1e343109abe61b3b72")
        (class-extensionality primitive "d803dfc9eb4aaf204ccfc3c4fda38341")
        (complement-in-membership primitive "9b47ec72ddf417c882c1db2a6436b57c")
        (complement-in-set-closure primitive "c1eb6f3735b80d8e036afb957f0219a4")
        (dom-fun-membership primitive "4252345ba2687ee0a9d1b466b4629114")
        (dom-membership primitive "ed8b30d0cf81afe8c5a28189f60a539a")
        (dom-of-fun primitive "5dad4d380087dcea1e359832cccef7b5")
        (empty-set-has-no-members primitive "99826363890d877513f8ce0a414f34d2")
        (empty-set-is-set primitive "a1c9669d44d6f94a02a05b5ef9778ec4")
        (eq-subst-membership primitive "72f64eb1bfd52cce52fbae3093706beb")
        (equality-symmetry primitive "e404e3ecf4e7967fa14082ea55e73686")
        (equality-transitivity primitive "edd07ec4bd5e9341a8fd95b5a75aed23")
        (extensionality primitive "9e1cf8d355533c1eba71c87f575d1ca3")
        (fun-apply-type primitive "d33ea14af3fb00c64a1fed9e488dd17f")
        (fun-codomain-iff primitive "db58b3eb184101f6d00617392bb2cb6f")
        (fun-domain-apply-def primitive "26600d8b50f55639d5fd7d6299b69148")
        (fun-domain-elements-are-sets primitive "5eaf8e8dda12007040c44279e147957d")
        (fun-elements-are-sets primitive "810569d843bbacd510886af6764f0981")
        (fun-no-junk primitive "2aabfc9d5dab3ebca477e0ec749deddb")
        (fun-set-iff primitive "ceb55ebf37ea0819787cff01abd4975f")
        (image-set primitive "3065f0d0ba25149b09056ea006cd831c")
        (intersection-decompose primitive "b8681c5e225ec77201370d119f9b0b63")
        (intersection-membership primitive "7394fd475ec6fabffceb3e10ffdf73a7")
        (intersection-set-closure primitive "e91d3ab96974f4ffae297c8103423bee")
        (is-fun-def primitive "37861dc022078cbc8fc9ea2845d08c18")
        (length-in-nn primitive "aab94e9d0f31a06e0a92b8ea756a81af")
        (length-of-empty primitive "bbabc8ded40ef11f63dad98f129a9f55")
        (limit-ord-is-sup primitive "17e495f5c7af1a0f556b489974067430")
        (list-sethood primitive "e2411a7d75dea24d4c4c4c96af2d7190")
        (make-set-empty primitive "0bb0726f1ed37515fdf8b9d1fe2df4df")
        (make-set-membership primitive "167f1b6a184b991fea534cedf9bae24e")
        (make-set-sethood primitive "52975aace63be0e899f09e638428be56")
        (membership-implies-sethood primitive "9906bffbfa93085de12c36cbe4b39c92")
        (neg-inf-lower-bound primitive "3a0f1f8de8e2d900936b30a36c423048")
        (nn-add-assoc primitive "b7aa46bbf7e1f4d0c291defb790024db")
        (nn-add-closed primitive "25dbefd205a7b77a8cec63eef7996850")
        (nn-add-comm primitive "2770beb0abc27b1051aeaf6fdd7bc237")
        (nn-add-zero primitive "6770b688a840d5e88c43377ba64f8ade")
        (nn-distributive primitive "7e4b859f45bdeeb2c5cdace09ad58e5e")
        (nn-induction primitive "3369404b8af2b1ffa4e46767918d1c2a")
        (nn-is-set primitive "3178d92c052b29f0b9a21bec586fb485")
        (nn-mul-assoc primitive "340bdf5127f80e6a55e61e0e8fb37e35")
        (nn-mul-closed primitive "282a6bab1b668daff27a3cac136fe26e")
        (nn-mul-comm primitive "e5194bd836c929c879f51c53c292c15c")
        (nn-not-a-list primitive "a944baf34435ed46cf1eafc88e38f864")
        (nn-one-mul primitive "1fe9f688062d5d3fc61d19879221fe9a")
        (nn-subset-ord primitive "40f660f7d6084d5bf2c425e60b179418")
        (nn-subset-zz primitive "6d9c8366538d15275142368402411aa6")
        (nn-succ-closed primitive "23d132bc038128817532ade7b19edcfe")
        (nn-zero-in primitive "03727326f50b7a26e22c5f6d1a4913e8")
        (nth-in-range primitive "ae09be7f228e984837388970d92192bf")
        (ord-le-antisymm primitive "c1caa7a457796ea4157a92bb38470814")
        (ord-le-closure primitive "0161f658dd91a5adfc8717e5dfd17d49")
        (ord-le-nn-compat primitive "644649cbbd8df9a847f27ab97a5d7a0e")
        (ord-le-refl primitive "75a04ac52fd3a54f0b89689779bf043f")
        (ord-le-total primitive "bb6fef09d7b4083fe5d42bd40300d8c0")
        (ord-le-trans primitive "e4ac690cce35c722972349d0baa32a37")
        (ord-segment-is-set primitive "0605166c8e4f915419b0721bb9ab6887")
        (ord-segment-limit primitive "4bf2b1842153ddccc7829bcffb81b52b")
        (ord-segment-membership primitive "d4971907bb7fc39203745984d80be48e")
        (ord-segment-succ primitive "bfddd9852c1fb5feda407912ad271040")
        (ord-segment-zero primitive "35bb87630c112b5b01f1003328dd39d2")
        (ord-succ-above primitive "43181acd178ea4319c3ea2ac5cf92afd")
        (ord-succ-immediate primitive "bf79d5a999efb6b7e8348f4b95ddc3fb")
        (ord-succ-in primitive "fdd0703ae52d6ec1cfb7472cad439d65")
        (ord-succ-injective primitive "45d3a292487ce484c9aa910e6cb76f4b")
        (ord-succ-nn primitive "90f17c9cc0575433ba515e17adb3c2fb")
        (ord-zero-least primitive "a1a2706c7d71dd15675907a7183a81cd")
        (pairing primitive "b544f27e8a1347af25429dbb9e556177")
        (pairing-membership primitive "16bc21faf0fb6ceb2b80810044ea448d")
        (partial-fun-binary-membership primitive "ef160edaef7ee2f028865d9949e650c1")
        (partial-fun-binary-sethood primitive "e2d779eaf8fbd6461992415804bc5678")
        (partial-fun-membership primitive "51b30ee755bd61a5da7023232d07fabf")
        (pos-inf-upper-bound primitive "179ad409e541788b8edc6febe5560a4e")
        (power-neg primitive "ed9c58d0d7ff938cd597670c6cd72fd7")
        (power-set primitive "8b232ca92326751a3c9aaa96ebc6f303")
        (power-set-membership primitive "0bb543fc55853cc7472efcc9d6edf0fa")
        (power-succ primitive "d5c06fd4fb6050151abb1b5b10a31e29")
        (power-typing-nonneg primitive "e80003bad63f079b80d653063d95d7a7")
        (power-zero primitive "5443d0f2f17d78e166b0c70692566498")
        (qq-add-assoc primitive "4e597069cf7b52d7c40e84c3488e9929")
        (qq-add-closed primitive "65b55791f48d9efa7dabc3dc6a3ec828")
        (qq-add-comm primitive "df882e99c04e3b8a5266f5405a40f6be")
        (qq-add-zero primitive "f0ac4b03d7fae853de563ec286ae9b01")
        (qq-distributive primitive "702d9455a6a3ba4de63be9c06800ac5c")
        (qq-is-fraction primitive "6f8af60ec5d79235667855564c6f405d")
        (qq-is-set primitive "6e3c33f6c8ec45c5141ba8d61d8e1632")
        (qq-mul-assoc primitive "c14deb3d8f219fdd74a653634c5e7b30")
        (qq-mul-closed primitive "e404ac6c4d7ae8be1d3f69b2e690640d")
        (qq-mul-comm primitive "35db4ad14ad3a51e4344c50d15c59c73")
        (qq-neg-closed primitive "6ccf903803cd664934f2ee7343f4f5c0")
        (qq-neg-inverse primitive "f467d3fda9f397e606a8ba09fb87bcd0")
        (qq-one-in primitive "49dc1b90cc78f4452b3f7b905c291a9d")
        (qq-one-mul primitive "50c351fd62cba6c32ff796f4ce0494c6")
        (qq-recip-closed primitive "0535a8c9cedb58e0bb08793d861a1629")
        (qq-recip-inverse primitive "8981505dd5adcdc5bfacfdabfddb203e")
        (qq-subset-rr primitive "61e1dccc7db29c5931d9d750093e0762")
        (qq-zero-in primitive "eb2828a4a4b165644df2b46e6530eedc")
        (quasi-eq-def primitive "64e91518a626fa0c3fe0e05f6651eb70")
        (quasi-eq-reflexivity primitive "bdce11fdbb925110a37ab560a3d500d4")
        (quasi-eq-subst-membership primitive "5fb9365e0c171c7a431b6fd97409c812")
        (quasi-eq-symmetry primitive "497ce22b78f6a5b0eec0188149b6c701")
        (quasi-eq-transitivity primitive "e9a119bedc62fee121cd378e91c32c1f")
        (recip-defined-nonzero primitive "54ab56d7608567c7c5f5ddfa11bf0328")
        (res-apply primitive "6739a0cb9670511c9f8035880290c67e")
        (res-codomain primitive "22e49fe2778a27822e53683426dc7177")
        (res-typing primitive "5e606f1ac1759cde70e34fca67ccc17b")
        (rr-add-assoc primitive "7b6f3d334982715c7da956e9b898fa23")
        (rr-add-closed primitive "eacfb7538297fc545f30a23b40efe61a")
        (rr-add-comm primitive "7470777eaa54b853ad2e6515ddf3bea3")
        (rr-add-zero primitive "fb8c4b989f32892e22c7642be864fefa")
        (rr-distributive primitive "2549ffd6a8f628c47f54e3b82b199897")
        (rr-is-set primitive "89a20b3825f5d68751522f35d5de4225")
        (rr-leq-add-compat primitive "56dc33dc16d27243dea1e8e147f22094")
        (rr-leq-antisymmetric primitive "8d3eaa5f53826e5f4723df9b160e1ebf")
        (rr-leq-mul-nonneg primitive "b52b259b9a11c029143c0e4caf082e95")
        (rr-leq-reflexive primitive "618fb064d424128ce02f023a484fc433")
        (rr-leq-total primitive "3a2bfa79510b54df7049766a5c4d2f6b")
        (rr-leq-transitive primitive "27c952ab89ea23ea30b2d31f41292513")
        (rr-mul-assoc primitive "09223c435770aa8a74861f109e989a87")
        (rr-mul-closed primitive "e8df44fb4c634954884dadd662858ed1")
        (rr-mul-comm primitive "b8cf8f8641aacbb4d14fcdfba1fc1165")
        (rr-neg-closed primitive "1c8addcad9a4d0afc17b5ff2f39e4bdf")
        (rr-neg-inverse primitive "eeb7e703955e4e1ad890c8fd00769321")
        (rr-one-in primitive "75e32f6df19ef449567928d260a75e08")
        (rr-one-mul primitive "95f66ec0092d3fe5641e5f9f42f40797")
        (rr-recip-closed primitive "522abdbebbf5a42c8a7c85314c4a8b8b")
        (rr-recip-inverse primitive "e5dbc6a6339dca951abe35c3fb42b619")
        (rr-star-leq-antisymmetric primitive "a86fa49c7aa76a07d68fb1c0f1ff47f8")
        (rr-star-leq-domain primitive "8b57474d522539a901e13aa33a9d56b7")
        (rr-subset-cc primitive "33f50e51e95ff47be66596eb7badc928")
        (rr-sup-in primitive "672a7391cc559f8a6d2e6d747871514d")
        (rr-sup-least primitive "bbf3f61ca70359e79e09afad1a827a60")
        (rr-sup-upper primitive "68f81359cf52e49ff64630e6d617d7e3")
        (rr-zero-in primitive "622d26195e99d845b04fe1eff73c3ba3")
        (subset-def primitive "7f5d14e26a0b6a86207f78c32f6f32f8")
        (subset-set primitive "39ad8de5ea4fe901537674f8b4d73490")
        (sup-ord-empty primitive "2edabb4d754578025c70f4bac6af7fb3")
        (sup-ord-in primitive "bf01a75eb5c9b8e8c275fef7330288a6")
        (sup-ord-least primitive "af5ea0efe8fbd24ca52f58dfc926f8e3")
        (sup-ord-succ-segment primitive "d07c1a65c91a79442e4c3dd45343d535")
        (sup-ord-upper primitive "a4736597298fc16496e18c740ed60bfa")
        (transfinite-induction primitive "21270a19f2eceee2c38101328ea02a7f")
        (tuple-equality-decompose primitive "-")
        (tuple-members-are-sets primitive "7e9e46285e3611c9ce2373d0f06f9054")
        (tuples-sethood primitive "20fda858a0d25e15628d9a904b960e9b")
        (union-decompose primitive "017c61bd759538ac902c6b22d2362e86")
        (union-membership primitive "e3db6382d78d6ab60331c3ef6ad37868")
        (union-set-closure primitive "1b91406d206e346feb10ddbd20fcce83")
        (zz-add-assoc primitive "9cfcc27ce5abc01710ffced98f1407de")
        (zz-add-closed primitive "3539151dee2912e08b92f5c48c9d84e6")
        (zz-add-comm primitive "6a879633c85e5373f6bc846868a914d8")
        (zz-add-zero primitive "e902ce6e7792d7cc22fc2278e7bf21bc")
        (zz-distributive primitive "ffcef12289748123437715075bcb32b2")
        (zz-generated-by-nn primitive "9f68d1a4f340741e5c7eaf2aa7caf93f")
        (zz-is-set primitive "175e8cee11f8bf9afd48d4a6c634ad2f")
        (zz-mul-assoc primitive "2644b6c2f4ca54e821f45099dc871ccf")
        (zz-mul-closed primitive "71cd7272f2d0dd4f961576dcd0c1e3f2")
        (zz-mul-comm primitive "8d32519f2226f6758ac677358a8f78e0")
        (zz-neg-closed primitive "ff10a43600538cb226eaf2b4943665ef")
        (zz-neg-inverse primitive "bf51f50217e2d77ee8bf4b7b6c4be12e")
        (zz-one-in primitive "6ff9d283b5e65b0f318bbfeaa3f25355")
        (zz-one-mul primitive "d156f0b80eff16a363e586dda61adb1f")
        (zz-subset-qq primitive "e4cd33ffb2e9e3c646c9237327ad18c6")
        (zz-zero-in primitive "a848e1566429a20970bfd4593c8fe2cb"))))
    (if name
        (let ((e (assq name table)))
          (and e (eq? (cadr e) kind)
               (string=? (caddr e) (if f (mark-text-hash f) "-"))))
        (begin
          (display ";; marked `definitional' without a defining command (a fixed list, to be emptied): ")
          (let ((ds (filter (lambda (e) (eq? (cadr e) 'definitional)) table)))
            (display (length ds)) (display ":")
            (for-each (lambda (e) (display " ") (display (car e))) ds) (newline)
            (display ";; primitive axioms (a fixed list): ") (display (- (length table) (length ds))) (newline))))))

;;; -> the formulas owed, each as a list of alternatives, of which one suffices.
;;; LIM is #f, or (l expr); INDEX is NN or ORD.
(define (recursion-obligations name params base n v step index lim)
  (define used (list name params base n v step lim))
  (define g (let next ((s 'g_))
              (if (or (constant-symbol? s) (any (lambda (e) (formula-mentions? s e)) used)
                      (any (lambda (e) (memq s (map car (formula-binder-names e)))) (list base step lim)))
                  (next (symbol-append s 'w_))
                  s)))
  (define (calls->g e)
    (cond ((not (pair? e)) e)
          ;; a call with the parameters as they stand; another one stays and is refused below
          ((and (eq? (car e) name) (list? e) (= (length e) (+ (length params) 2))
                (equal? (list-head (cdr e) (length params)) params))
           (list g (car (last-pair e))))
          ((list? e) (cons (calls->g (car e)) (map calls->g (cdr e))))
          (else e)))
  (define (gone e)                       ; E, in which the constant must not occur any more, in any position
    (if (formula-mentions? name e)
        (definition-fault! "recursion" name
          "still occurs after its recursive calls are replaced: a call with other parameters, or a bare mention"))
    e)
  (define (owed vars guard t)
    (let ((vars (if (memq g (free-vars t)) (append params (list g) vars) (append params vars)))
          (core (list 'IMPLIES (list '= t t) (list 'IN t 'SET))))
      (fold-right (lambda (x b) (list 'FORALL x b))
                  (if guard (list 'IMPLIES guard core) core) vars)))
  (define (sets? known t) (not (pi--value-may-be-class? known t)))
  (gone base)
  (let* ((s1 (subst-free v (list g n) (gone (calls->g step))))
         (in (list 'IN n index))
         (s0 (and (eq? index 'NN) (not (formula-mentions? name step)) step))     ; v left free
         (l1 (and lim (gone (calls->g (cadr lim))))))
    (append
      (if (or (sets? '() base) (and s0 (sets? (list in) s0))) '()
          (list (append (if s0 (list (owed (list n v) in s0)) '()) (list (owed '() #f base)))))
      (if (sets? (list in) s1) '() (list (list (owed (list n) in s1))))
      (if (or (not lim) (sets? '() l1)) '()
          (list (list (owed (list (car lim)) (list 'LIMIT-ORD (car lim)) l1)))))))

(define (check-recursion-gives-sets! name axioms params base n v step index lim)
  (if (not (recursion-exception? name axioms))
      (for-each
        (lambda (alternatives)
          (if (not (any (lambda (thm)
                          (let ((f (proven-statement thm)))
                            (and f (any (lambda (o) (statement-covers? f o)) alternatives))))
                        (hash-table-ref/default *definition-witnesses* name '())))
              (definition-fault! "recursion" name
                (string-append "may have a value that is no set; prove  "
                  (expression->string (car alternatives))
                  "  and cite it first:  (definition-witness! '" (symbol->string name) " 'THEOREM)"))))
        (recursion-obligations name params base n v step index lim))))

;;; -> (certified) | (owes-term OWED) | (owes-existence OWED), OWED the formula to be proven.
(define (definition-status name axioms)
  (define (satisfiable)                  ; NAME itself may be a fixed head: bind another symbol
    (let ((v (let next ((s (symbol-append name '-w_)))
               (if (or (constant-symbol? s) (any (lambda (ax) (formula-mentions? s (cdr ax))) axioms))
                   (next (symbol-append s 'w_))
                   s))))
      (define (rename e)
        (cond ((eq? e name) v)
              ((pair? e) (cons (rename (car e)) (rename (cdr e))))
              ((and (functoid? e) (formula-mentions? name e))
               (error "def-constant: a functoid body mentions the constant" name))
              (else e)))
      (list 'owes-existence
            (list 'FORSOME v
                  (let loop ((as (map (lambda (ax) (rename (cdr ax))) axioms)))
                    (if (null? (cdr as)) (car as) (list 'AND (car as) (loop (cdr as)))))))))
  (define (denotes guards wrap t)
    (if (pi--defined? (map (lambda (g) (%%make-concrete-wff g #f #f))
                           (append-map pi--and-conjuncts guards))
                      t 0)
        '(certified)
        (list 'owes-term (wrap (list '= t t)))))
  (if (not (= (length axioms) 1))
      (satisfiable)
      ;; WRAP puts the universals and hypotheses peeled so far back around a formula
      (let peel ((f (cdar axioms)) (vars '()) (guards '()) (wrap (lambda (b) b)))
        (cond
          ((not (and (pair? f) (= (length f) 3))) (satisfiable))
          ((and (eq? (car f) 'FORALL) (not (memq (cadr f) vars))
                (not (any (lambda (g) (memq (cadr f) (free-vars g))) guards)))
           (let ((v (cadr f)))
             (peel (caddr f) (cons v vars) guards (lambda (b) (wrap (list 'FORALL v b))))))
          ((and (eq? (car f) 'IMPLIES) (not (formula-mentions? name (cadr f))))
           (let ((h (cadr f)))
             (peel (caddr f) vars (cons h guards) (lambda (b) (wrap (list 'IMPLIES h b))))))
          ((not (memq (car f) '(= == IFF))) (satisfiable))
          ((formula-mentions? name (caddr f)) (satisfiable))
          ((eq? (cadr f) name)
           (if (and (null? vars) (null? guards) (not (eq? (car f) 'IFF)))
               (denotes '() wrap (caddr f))
               (satisfiable)))
          ((not (let ((l (cadr f)))
                  (and (pair? l) (eq? (car l) name) (list? l)
                       (every (lambda (a) (memq a vars)) (cdr l))
                       (every (lambda (v) (memq v (cdr l))) vars)
                       (= (length vars) (length (cdr l)) (length (delete-duplicates vars eq?))))))
           (satisfiable))
          ((eq? (car f) '=) (denotes guards wrap (caddr f)))
          (#t '(certified))))))

;;; Does the cited theorem settle what is owed?  It must be proven with nothing owed itself.
(define (definition-witnessed? name owed)
  (define (settles? f)
    (and f
         (or (alpha-equiv? f owed)
             (let strip ((f f) (o owed))         ; the body  t in X  for  t = t
               (cond ((not (and (pair? f) (pair? o) (= (length f) 3) (= (length o) 3))) #f)
                     ((and (eq? (car f) 'FORALL) (eq? (car o) 'FORALL))
                      (strip (subst-free (cadr f) (cadr o) (caddr f)) (caddr o)))
                     ((and (eq? (car f) 'IMPLIES) (eq? (car o) 'IMPLIES))
                      (and (alpha-equiv? (cadr f) (cadr o)) (strip (caddr f) (caddr o))))
                     ((and (eq? (car f) 'IN) (eq? (car o) '=)) (alpha-equiv? (cadr f) (cadr o)))
                     (else #f))))))
  (any (lambda (thm) (settles? (proven-statement thm)))
       (hash-table-ref/default *definition-witnesses* name '())))

(define (check-denotation! name axioms)
  (let ((st (definition-status name axioms)))
    (if (not (or (eq? (car st) 'certified) (definition-witnessed? name (cadr st))))
        (definition-fault! "definition" name
          (string-append
           (if (eq? (car st) 'owes-term)
               "is equated with a term that is not known to denote; prove  "
               "is not given by an equation for it; prove that something satisfies its axioms,  ")
           (expression->string (cadr st))
           (if (eq? (car st) 'owes-term) "  (or that the term is in some class)" "")
           "  and cite it first:  (definition-witness! '" (symbol->string name) " 'THEOREM)")))))

;;; A head defined by an axiom that APPLIES it must be predicative (2026-12-15): no binder of the
;;; hypotheses or of the right side may range over proper classes.  Otherwise  H(p) == if(phi(p), 1, 0)
;;; gives the class {p | H(p) = 1} for a phi that NBG comprehension refuses.  A predicate (an IFF)
;;; may be impredicative: the test looks through it, and refuses the comprehension instead.
(define (check-predicative-definition! who name formulas)
  (define (iff-core? f)
    (and (pair? f)
         (case (car f)
           ((FORALL IMPLIES) (iff-core? (caddr f)))
           ((IFF) (and (pair? (cadr f)) (eq? (car (cadr f)) name)))
           (else #f))))
  (for-each
    (lambda (f)
      (let* ((body (and (not (iff-core? f)) (pi--via-equation-body name f)))
             (bad (and body (pi--comp-unconfined-binder body))))
        (if bad (definition-fault! who name
                  (string-append "has a binder not confined to sets in its definition, "
                                 (pi--offender-description bad))))))
    formulas))

;;; MODE, what the caller has checked already: #f nothing; `recursion', by the two recursion commands
;;; (structure-library/ordinals.scm): their equations mention the constant on the right, at the smaller
;;; argument, and it has a value there; `checked', by def-predicate.  It is an argument and no
;;; variable (2026-12-16): a variable bound around this call kept its value after a refusal.
(define (library--add-definition! th const-name char-axioms0 mode)
  (define char-axioms (own-copy char-axioms0))       ; expressions.scm
  (refuse-bound-name! const-name)                    ; before anything is written (2026-12-15)
  (if (not (and (assq const-name (library-definitions th))       ; given again, whole: nothing changes (2026-12-16)
                (same-definition? (list const-name) char-axioms)))
      (library--new-definition! th const-name char-axioms mode))
  const-name)

(define (library--new-definition! th const-name char-axioms mode)
  ;; its own name on the right is part 14's business: such a constant owes an existence proof
  (check-definition--ask! "definition" (list const-name) char-axioms '()
                          (if (eq? mode 'checked) 'checked #t))
  (check-predicative-definition! "definition" const-name (map cdr char-axioms))
  (if (not mode)
      (check-denotation! const-name char-axioms))
  (grant-definition! (list const-name) char-axioms)  ; after the last check
  (for-each (lambda (pair)
              (install-theorem! (car pair) (cdr pair)))
            char-axioms)
  (log-library! th)
  (set-library-definitions! th
    (cons (cons const-name char-axioms)
          (filter (lambda (d) (not (eq? (car d) const-name))) (library-definitions th))))   ; given again
  (pi-note-definition-change!)                       ; the predicativity index reads that list
  ;; A defined constant is a constant head, not a function variable.
  (register-constant! const-name 'defined-fn)
  const-name)

;;; STRING SYNTAX AT A DEFINING COMMAND (the user, 2026-12-15).  A formula or a term may be given
;;; as a string; the command converts it here, at its entry, and from then on everything is as for
;;; an expression.  The parser knows no constant, so the new name reads as any other.  A string
;;; that does not parse is refused before anything is written.  add-axiom!, support and
;;; install-theorem! take no strings.
(define (surface->expression who name x)
  (if (string? x)
      (let ((r (call-with-current-continuation
                 (lambda (k)
                   (with-exception-handler
                     (lambda (c) (k (cons 'refused (if (condition? c) (condition/report-string c) "no formula"))))
                     (lambda ()
                       (cons 'read (expand-destructuring-quantifiers (vnb-parse-tokens (vnb-tokenize x))))))))))
        (if (eq? (car r) 'refused)
            (error (string-append who ": the string given for `" (write-to-string name)
                                  "' does not parse: " (cdr r)))
            (cdr r)))
      x))

;;; User-facing: (def-constant 'NAME '(ax1 formula1) '(ax2 formula2) ...)
;;; WHAT IT DEFINES MUST EXIST.  The logic takes every constant to denote, c = c.  So after
;;; weirdo == recip(0)  the term recip(0) would denote, and FALSITY follows; a property that
;;; nothing has (x in c iff not x in x) is as bad.  An equation is accepted when its right side
;;; is certified to denote; otherwise, and for a property, cite a theorem first, with
;;; definition-witness! (below).  Uniqueness is not required.
(define (def-constant const-name . char-axiom-specs)
  (fluid-let ((*current-provenance* 'definitional))
    (add-definition! *library* const-name
      (map (lambda (spec) (cons (car spec) (surface->expression "def-constant" (car spec) (cadr spec))))
           char-axiom-specs))))

;;; -----------------------------------------------------------------------
;;; def-operator (GUARDDEF item 5, 2026-10-24): the defining command for a head that is
;;; ALREADY REGISTERED (a term former of *wff-term-form-heads*, or a `register-constant!'
;;; operator) and is defined later by ONE quasi-equation.  `def-constant' cannot take such
;;; a head: it re-registers the head as `defined-fn'.  Until this command the six such
;;; definitions in the tree (eplus-def, etimes-def, rpow-def, real-part-def, imag-part-def,
;;; magnitude-def) were each a hand-written `definitional' fluid-let around `add-axiom!',
;;; the shape of the etimes scar (2026-09-18), and the value row of the beta certificate
;;; (`pi--defined-fn-values', `chk-defined-fn-values') found them by building the name
;;; HEAD-def, so any theorem so named and so stamped was read as a definition.
;;;
;;;   (def-operator 'AXIOM-NAME FORMULA [REASON])
;;;
;;; FORMULA is (== HEAD rhs) or (FORALL v1 .. (FORALL vk (== (HEAD v1 .. vk) rhs))), the
;;; vi distinct.  REFUSED: an IMPLIES anywhere in FORMULA (an unguarded equation determines
;;; the head everywhere, and is a model whatever rhs is); a strict `='; HEAD occurring in
;;; rhs; HEAD not already registered (`def-constant''s job); HEAD already defined by
;;; def-operator or in `library-definitions'.  Installs FORMULA under `definitional' by
;;; `add-axiom!' (as the six sites did, so statements, macetes and bills are unchanged),
;;; keeps the head's registration, applies `declare-named-only!' BEFORE the install when
;;; the left side is the bare head (REASON, or a standard one; a live rewrite of a bare
;;; constant would turn every mention of it into its definiens), and records
;;; (HEAD . AXIOM-NAME) in `*defined-operators*', which the value row reads.
(define *defined-operators* '())

(define (defined-operator-axiom head)
  (let ((e (and (symbol? head) (assq head *defined-operators*))))
    (and e (cdr e))))

(define (def-operator axiom-name formula #!optional reason)
  (define (refuse msg) (error (string-append "def-operator: " msg) axiom-name formula))
  (define (mentions? x e)
    (or (eq? x e) (and (pair? e) (or (mentions? x (car e)) (mentions? x (cdr e))))))
  (set! formula (surface->expression "def-operator" axiom-name formula))
  (if (not (symbol? axiom-name)) (refuse "the axiom name must be a symbol"))
  (let ((why (statement-fault formula
               (if (and (pair? formula) (eq? (car formula) '==) (pair? (cdr formula))) (list (cadr formula)) '()))))
    (if why (refuse (statement-fault-message axiom-name why))))
  (if (installed-statement axiom-name) (refuse "the axiom name already names a statement"))
  (if (mentions? 'IMPLIES formula)
      (refuse "an implication: def-operator takes one UNGUARDED quasi-equation"))
  (let peel ((e formula) (vars '()))
    (cond
      ((and (pair? e) (eq? (car e) 'FORALL) (= (length e) 3) (symbol? (cadr e)))
       (peel (caddr e) (cons (cadr e) vars)))
      ((not (and (pair? e) (memq (car e) '(= ==)) (= (length e) 3)))
       (refuse "not (FORALL .. (== (HEAD ..) rhs)) or (== HEAD rhs)"))
      ((eq? (car e) '=)
       (refuse "a strict `=': a definition by def-operator is a quasi-equation `=='"))
      (#t
       (let* ((lhs (cadr e)) (rhs (caddr e))
              (bare? (symbol? lhs))
              (head (if bare? lhs (and (pair? lhs) (car lhs))))
              (args (if bare? '() (and (pair? lhs) (cdr lhs)))))
         (cond
           ((not (symbol? head)) (refuse "the left-hand side is not a head"))
           ((not (and (list? args) (every symbol? args) (every (lambda (a) (memq a vars)) args)
                      (= (length args) (length (delete-duplicates args eq?)))
                      (= (length args) (length vars))))
            (refuse "the left-hand side's arguments must be the distinct quantified variables"))
           ((mentions? head rhs) (refuse "the head occurs in its own right-hand side"))
           ((find-first (lambda (v) (not (constant-symbol? v))) (free-vars formula))
            (refuse "the formula has a free variable"))
           ((begin (if (and *definition-release-hook* (defined-operator-axiom head)      ; extend-band.scm
                            (not (returning-definition? (list head) (list (cons axiom-name formula)))))
                       (*definition-release-hook* head))
                   (def-operator--prior-axiom head) #f) #f)    ; raises when there is one
           ((begin (check-denotation! head (list (cons axiom-name formula)))
                   (check-predicative-definition! "def-operator" head (list formula)) #f) #f)
           ((not (constant-head? head))
            (refuse "the head is not registered: a fresh head is defined by def-constant"))
           ;; the same text again, after its statement was retracted: its file is loaded again
           ((and (defined-operator-axiom head)
                 (not (returning-definition? (list head) (list (cons axiom-name formula)))))
            (refuse "the head is already defined by def-operator"))
           ((assq head (library-definitions *library*))
            (refuse "the head already has a library-definitions entry"))
           (#t
            (grant-definition! (list head) (list (cons axiom-name formula)))
            (if bare?
                (declare-named-only! axiom-name
                  (if (default-object? reason)
                      "left-hand side is a bare constant: as a live rewrite it would turn every mention of it into its definiens"
                      reason)))
            (fluid-let ((*current-provenance* 'definitional))
              (add-axiom! *library* axiom-name formula))
            (set! *defined-operators* (cons (cons head axiom-name) (del-assq head *defined-operators*)))
            (pi-note-definition-change!)
            axiom-name)))))))

;;; A head that some axiom already speaks of is not free to be defined: `succ(x) == 0'
;;; contradicts the axioms of NN (2026-12-15).  An accessor, functoid or predicate has its
;;; definition already.
(define (def-operator--prior-axiom head)
  (let ((kind (hash-table-ref/default *constant-registry* head #f))
        (ax (find-first (lambda (ax) (formula-mentions? head (cdr ax))) (library-axioms *library*))))
    (cond ((memq kind '(accessor functoid predicate defined-fn))
           (definition-fault! "def-operator" head "is defined already"))
          ((or (memq head *language-heads*) (memq head *pi-arith-total-heads*))    ; read as total (2026-12-16)
           (definition-fault! "def-operator" head "has its meaning from the calculators or the syntax"))
          (ax (definition-fault! "def-operator" head
                (string-append "is a primitive: the axiom `" (write-to-string (car ax)) "' speaks of it")))
          (else #f))))

;;; Display all definitions in the current theory.
(define (display-definitions)
  (let ((defs (library-definitions *library*)))
    (if (null? defs)
        (display "No definitions.\n")
        (for-each
          (lambda (entry)
            (display "CONSTANT: ")
            (display (car entry))
            (newline)
            (for-each
              (lambda (ax)
                (display "  [")
                (display (car ax))
                (display "] ")
                (write (cdr ax))
                (newline))
              (cdr entry)))
          (reverse defs)))))

;;; Display the Proof Support Set: every name registered via (support ...)
;;; with its formula.  PSS entries are logically theorems we accept
;;; without a machine-checked proof; this lists them for review.
(define (display-pss)
  (let ((names (reverse *support-theorem-names*)))
    (cond
      ((null? names)
       (display "No PSS entries.\n"))
      (else
       (display "Proof Support Set (")
       (display (length names))
       (display " entries):\n\n")
       (for-each
         (lambda (name)
           (display name) (newline)
           (display "    ")
           (write (lookup-theorem name))
           (newline) (newline))
         names)))))

;;; Display every warranted statement, grouped by warrant kind (weakest
;;; first).  Triage view: the `hand-wave' and `well-known' groups are the
;;; ones most worth discharging into informal or formal proofs later.
(define (display-warrants)
  (let ((any #f))
    (for-each
      (lambda (kind)
        (let ((names (filter (lambda (n)
                               (let ((w (warrant-of n)))
                                 (and w (eq? (car w) kind))))
                             (sort (hash-table-keys *warrants*)
                                   (lambda (a b)
                                     (string<? (symbol->string a)
                                               (symbol->string b)))))))
          (unless (null? names)
            (set! any #t)
            (display kind) (display " (") (display (length names))
            (display "):\n")
            (for-each
              (lambda (n)
                (display "    ") (display n) (display " -- ")
                (display (cdr (warrant-of n))) (newline))
              names)
            (newline))))
      *warrant-kinds*)
    (unless any (display "No warrants recorded.\n"))))

;;; Install a named predicate defined by class membership.
;;; (def-predicate 'P 'S) adds axiom: (FORALL x (IFF (P x) (IN x S)))
(define (def-predicate name class-expr)
  ;; only for the two predicates of this file; structures.scm has the command, with its checks
  (grant-definition! (list name) (list (cons name `(FORALL x (IFF (,name x) (IN x ,class-expr))))))
  (register-operator! name 'predicate '(x))          ; the ONE table (operators.scm)
  (fluid-let ((*current-provenance* 'definitional))
    (add-axiom! *library* name
      `(FORALL x (IFF (,name x) (IN x ,class-expr))))))

;;; -----------------------------------------------------------------------
;;; The base VNB set theory
;;;
;;; Axioms from note.pdf:
;;;   SET is a class constant; (IN a SET) means "a is a set".
;;;   IS-SET is the corresponding predicate: (IS-SET a) <-> (IN a SET).
;;;
;;;   1. Membership implies sethood of left argument (only sets can be members):
;;;        (FORALL a (FORALL b (IMPLIES (IN a b) (IN a SET))))
;;;   2. Extensionality for sets:
;;;        (FORALL a (FORALL b (IMPLIES (AND (IN a SET) (IN b SET))
;;;                                     (IFF (= a b)
;;;                                          (FORALL x (IFF (IN x a) (IN x b)))))))
;;;   3. Empty set:
;;;        (IN EMPTY-SET SET)
;;;        (FORALL x (NOT (IN x EMPTY-SET)))
;;;   4. Pairing (both arguments must be sets):
;;;        (FORALL a (FORALL b (IMPLIES (AND (IN a SET) (IN b SET))
;;;                                     (IN (PAIR a b) SET))))
;;;        (FORALL a (FORALL b (IMPLIES (AND (IN a SET) (IN b SET))
;;;          (FORALL x (IFF (IN x (PAIR a b)) (OR (= x a) (= x b)))))))
;;;   5. Big union (binder form, see expressions.scm BIG-UNION):
;;;        (BIG-UNION z A body) = union_{z in A} body
;;;      The sketched ZF-style (UNION-SET a) is NOT taken as primitive;
;;;      VNB uses the indexed binder, with kernel rules
;;;      pi-big-union-{sethood, mem-intro, mem-elim}!.  The ZF form is
;;;      the special case (BIG-UNION s S s).
;;;   6. Power set:
;;;        (FORALL a (IMPLIES (IN a SET) (IN (POWER a) SET)))
;;;        (FORALL a (FORALL x (IFF (IN x (POWER a))
;;;                                  (AND (IN x SET)
;;;                                       (FORALL z (IMPLIES (IN z x) (IN z a)))))))
;;;   7. Separation:
;;;        (FORALL a (IMPLIES (IN a SET) (IN (SEP x a p) SET)))
;;;
;;; (We defer the full axiom list; the base theory starts with these.)

;;; NOTATION (2026-12-16, the user's decision).  A term form that no axiom speaks about gets its
;;; meaning by one line  forall v1 .. vk. FORM == rhs,  marked `definitional' by this check and not
;;; by hand.  The checkers and the calculators compute with these forms, so the right side is not
;;; free: it is the one they compute with, written here.
;;;   (f a b) .. five arguments, f a variable    the application to the tuple, (f (LIST a b))
;;;   (+ x y z) .. five terms, and *             the groups from the left, (+ (+ x y) z)
;;;   (- a b)                                    (+ a (- b))
;;; and, on RR only, the three cases statements below for abs, max and min; that such functions
;;; exist is proven later in the load, and `notation-existence-gate' (audit.scm) asks for it.
(define *notations* '())                  ; ((HEAD . number of arguments) NAME . FORMULA)

(define (notation-shape t)                ; the applications of variables and compound terms are one head
  (and (pair? t) (list? t) (pair? (cdr t))
       (cons (if (and (symbol? (car t)) (constant-symbol? (car t))) (car t) 'application)
             (length (cdr t)))))

(define (notation-right-side form)        ; #f: no notation for this form
  (let* ((h (car form)) (as (cdr form)) (n (length as)))
    (cond ((and (memq h '(+ *)) (<= 3 n 5))
           (fold-left (lambda (acc a) (list h acc a)) (list h (car as) (cadr as)) (cddr as)))
          ((and (eq? h '-) (= n 2)) (list '+ (car as) (list '- (cadr as))))
          ((and (symbol? h) (not (constant-symbol? h)) (<= 2 n 5)) (list h (cons 'LIST as)))
          (#t #f))))

(define (notation-cases-statement head)   ; the definitions by cases on RR
  (case head
    ((abs) '(FORALL x (IMPLIES (IN x RR)
               (AND (IMPLIES (<= 0 x) (= (abs x) x)) (IMPLIES (NOT (<= 0 x)) (= (abs x) (- x)))))))
    ((max) '(FORALL x (IMPLIES (IN x RR) (FORALL y (IMPLIES (IN y RR)
               (AND (IMPLIES (<= y x) (= (max x y) x)) (IMPLIES (NOT (<= y x)) (= (max x y) y))))))))
    ((min) '(FORALL x (IMPLIES (IN x RR) (FORALL y (IMPLIES (IN y RR)
               (AND (IMPLIES (<= x y) (= (min x y) x)) (IMPLIES (NOT (<= x y)) (= (min x y) y))))))))
    (else #f)))

;;; The name of an installed statement, or of a functoid, that mentions a term of SHAPE; or #f.
(define (notation-spoken-of shape)
  (define (in? e)
    (and (pair? e)
         (or (equal? (notation-shape e) shape)
             (let loop ((e e)) (and (pair? e) (or (in? (car e)) (loop (cdr e))))))))
  (or (find-first (lambda (n) (in? (hash-table-ref/default *theorem-table* n #f))) (hash-table-keys *theorem-table*))
      (find-first (lambda (n) (in? (cadr (hash-table-ref *functoid-registry* n)))) (hash-table-keys *functoid-registry*))))

(define (def-notation name formula #!optional th)
  (define (refuse msg) (error (string-append "def-notation: " msg) name formula))
  (set! formula (surface->expression "def-notation" name formula))
  (if (not (symbol? name)) (refuse "the name must be a symbol"))
  (let ((why (statement-fault formula '()))) (if why (refuse (statement-fault-message name why))))
  (let* ((cases (find-first (lambda (h) (alpha-equiv? formula (notation-cases-statement h))) '(abs max min)))
         (shape
          (if cases
              (cons cases (if (eq? cases 'abs) 1 2))
              (let peel ((e formula) (vars '()))
                (cond
                  ((and (pair? e) (eq? (car e) 'FORALL) (= (length e) 3) (symbol? (cadr e)))
                   (if (memq (cadr e) vars) (refuse "a variable is quantified twice"))
                   (peel (caddr e) (cons (cadr e) vars)))
                  ((not (and (pair? e) (eq? (car e) '==) (= (length e) 3) (pair? (cadr e)) (list? (cadr e))))
                   (refuse "not of the form  forall v1 .. vk. FORM == right side, with no hypothesis"))
                  (#t
                   (let* ((form (cadr e)) (rhs (notation-right-side form))
                          (vs (if (memq (car form) '(+ * -)) (cdr form) form)))
                     (if (not rhs) (refuse "a notation is for a variable applied to 2 to 5 arguments, for + and * with 3 to 5, for - with 2; another operator is defined by def-operator"))
                     (if (not (and (every symbol? vs) (= (length vs) (length (delete-duplicates vs eq?)))))
                         (refuse "the form must hold distinct variables and nothing else"))
                     (if (not (and (= (length vs) (length vars)) (every (lambda (v) (and (memq v vars) #t)) vs)))
                         (refuse "the variables of the form must be the quantified ones"))
                     (if (not (equal? (caddr e) rhs))
                         (refuse (string-append "the right side must be " (write-to-string rhs)
                                   ": the checkers compute with that meaning")))
                     (notation-shape form)))))))
         (old (assoc shape *notations*)))
    (cond
      ((and old (eq? (cadr old) name) (alpha-equiv? (cddr old) formula)
            (definition-axiom-stands? (cdr old)))
       name)                                                   ; the same line again
      (old (refuse (string-append "the form already has a notation, " (symbol->string (cadr old)))))
      ((installed-statement name) (refuse "the name already names a statement"))
      ((notation-spoken-of shape)
       => (lambda (n) (refuse (string-append "an installed statement already uses the form: " (symbol->string n)))))
      (#t
       (license-mark! name 'definitional formula)
       (fluid-let ((*current-provenance* 'definitional))
         (add-axiom! (if (default-object? th) *library* th) name formula))
       (set! *notations* (cons (cons shape (cons name formula)) *notations*))
       name))))

(define (make-vnb-base-library)
  (let ((th (make-library 'VNB-LIBRARY)))

    ;; FIRST, before any statement can use one of the forms
    (def-notation 'apply-tupling-2 '(FORALL f (FORALL a (FORALL b (== (f a b) (f (LIST a b)))))) th)
    (def-notation 'apply-tupling-3 '(FORALL f (FORALL a (FORALL b (FORALL c (== (f a b c) (f (LIST a b c))))))) th)
    (def-notation 'apply-tupling-4
      '(FORALL f (FORALL a (FORALL b (FORALL c (FORALL d (== (f a b c d) (f (LIST a b c d)))))))) th)
    (def-notation 'apply-tupling-5
      '(FORALL f (FORALL a (FORALL b (FORALL c (FORALL d (FORALL e (== (f a b c d e) (f (LIST a b c d e))))))))) th)
    (def-notation 'binary-minus-def '(FORALL a (FORALL b (== (- a b) (+ a (- b))))) th)
    (for-each
      (lambda (op word)
        (define (line n s) (def-notation (symbol-append word '- n '-notation) s th))
        (line '3 `(FORALL x (FORALL y (FORALL z (== (,op x y z) (,op (,op x y) z))))))
        (line '4 `(FORALL w (FORALL x (FORALL y (FORALL z (== (,op w x y z) (,op (,op (,op w x) y) z)))))))
        (line '5 `(FORALL v (FORALL w (FORALL x (FORALL y (FORALL z
                    (== (,op v w x y z) (,op (,op (,op (,op v w) x) y) z)))))))))
      '(+ *) '(plus times))

    (add-axiom! th 'membership-implies-sethood
      '(FORALL a (FORALL b (IMPLIES (IN a b) (IN a SET)))))

    (add-axiom! th 'subset-def
      '(FORALL A (FORALL B
          (IFF (SUBSET A B)
               (FORALL x (IMPLIES (IN x A) (IN x B)))))))

    (add-axiom! th 'subset-set
      '(FORALL A (SUBSET A SET)))

    (add-axiom! th 'extensionality
      '(FORALL a (FORALL b
          (IMPLIES (AND (IN a SET) (IN b SET))
                   (IFF (= a b)
                        (FORALL x (IFF (IN x a) (IN x b))))))))

    ;; Class-extensionality.  Two classes with the same elements are equal,
    ;; with no set-of-both precondition.  Foundational NBG axiom; comment at
    ;; ~line 259 of this file previously flagged its absence.  Needed to
    ;; conclude ORD is a set from "a set K has the same elements as ORD".
    (add-axiom! th 'class-extensionality
      '(FORALL A (FORALL B
          (IMPLIES (FORALL x (IFF (IN x A) (IN x B)))
                   (= A B)))))

    (add-axiom! th 'empty-set-is-set
      '(IN EMPTY-SET SET))

    (add-axiom! th 'empty-set-has-no-members
      '(FORALL x (NOT (IN x EMPTY-SET))))

    ;; Pairing requires both arguments to be sets; otherwise the membership
    ;; iff combined with membership-implies-sethood would force every class
    ;; into SET (any class a satisfies a ∈ PAIR(a,a) under the unconditional
    ;; iff, hence a ∈ SET, contradicting burali-forti).
    (add-axiom! th 'pairing
      '(FORALL a (FORALL b
          (IMPLIES (AND (IN a SET) (IN b SET))
                   (IN (PAIR a b) SET)))))

    (add-axiom! th 'pairing-membership
      '(FORALL a (FORALL b
          (IMPLIES (AND (IN a SET) (IN b SET))
                   (FORALL x
                     (IFF (IN x (PAIR a b))
                          (OR (= x a) (= x b))))))))

    (add-axiom! th 'power-set
      '(FORALL a (IMPLIES (IN a SET) (IN (POWER a) SET))))

    (add-axiom! th 'power-set-membership
      '(FORALL a (FORALL x
          (IFF (IN x (POWER a))
               (AND (IN x SET)
                    (FORALL z (IMPLIES (IN z x) (IN z a))))))))

    ;; CHOICE: if A is inhabited, (CHOICE A) is in A.
    ;; (REVIEW.md G-3) This is GLOBAL CHOICE in the NBG/Bourbaki sense:
    ;; A ranges over all classes, including proper classes such as ORD.
    ;; So `(CHOICE ORD) ∈ ORD` is asserted -- strictly stronger than ZFC's
    ;; Axiom of Choice (which is restricted to families of sets).  In
    ;; first-order set-theoretic terms this is the Hilbert ε for classes.
    (add-axiom! th 'choice-axiom
      '(FORALL A
          (IMPLIES (FORSOME x (IN x A))
                   (IN (CHOICE A) A))))

    ;; -------------------------------------------------------------------
    ;; Function spaces and Cartesian products: sethood
    ;;
    ;; FUN is a primitive class constructor, total over all classes.
    ;; (FUN A)   = all total functions whose domain is A  (primary form)
    ;; (FUN A B) = {f in (FUN A) : forall x in A, f(x) in B}  (derived form)
    ;;
    ;; FUN(A) is generally a proper class (functions can have any codomain).
    ;; FUN(A,B) is a set exactly when both A and B are sets.
    ;; When A is a set, members of FUN(A) and FUN(A,B) are sets.
    ;; (CARTESIAN A B) is a set iff both factors are.

    ;; -------------------------------------------------------------------
    ;; APPLICATION IS THE DESCRIPTION OVER THE GRAPH.
    ;;
    ;;    app-graph:  forall f, x.  (f x)  ==  IOTA y. (LIST x y) in f
    ;;
    ;; A FUNCTOID IS A CLASS, and a function is a functoid that happens to be a
    ;; set.  `(x a)' is well formed for any class x -- it always was, since
    ;; validate-wff! reads any compound with an unrecognised head as an
    ;; application -- and this axiom says what it MEANS.  `(NN 3)' is a term
    ;; which is simply undefined: no member of NN is a pair with first
    ;; coordinate 3.  Foundational decision, 2026-07-28; see
    ;; docs/functoids-and-functions.md for the argument.
    ;;
    ;; `==', not `=': both sides may be undefined and `=' is strict.
    ;;
    ;; UNGUARDED, and that is the point.  Guarding on IS-FUN(f) would restrict
    ;; the axiom to f in FUN(A) for a SET A (is-fun-def, below) -- exactly the
    ;; restriction it exists to remove.  It is safe unguarded because `f' is a
    ;; VARIABLE and an axiom is instantiated only at TERMS: the operators of the
    ;; language -- UNION, POWER, FUN, SEP, CHOICE, the structure accessors, every
    ;; def-functoid head -- are constant heads in *constant-registry*, and `CARR'
    ;; alone is not a term, only `(CARR s)' is.  So the axiom cannot be
    ;; instantiated at an operator and makes no claim about one.  Operators are
    ;; syntax; they are not objects, for the same reason POWER is not a set.
    ;;
    ;; n-ary application reduces to this by the existing tupling convention,
    ;; (f a_1 ... a_n) = (f (LIST a_1 ... a_n)) -- the apply-tupling-N axioms
    ;; (theorem-library/axioms.scm, described at structures.scm:620) -- so the
    ;; graph of a binary operation is a class of pairs ((a,b),c).
    ;;
    ;; NAMED-ONLY, and it must be: its left-hand side is a bare application with
    ;; both sides schema variables, so as a live macete it would rewrite EVERY
    ;; application in every goal into an IOTA.  Cite it by name.
    ;;
    ;; CONSEQUENCES: fun-domain-extensionality follows from fun-no-junk (below) and
    ;; class-extensionality, since a function IS its graph; it is a THEOREM since
    ;; 2026-12-15 (theorem-library/fun-ext-from-graph.scm).  res-typing / res-apply
    ;; become theorems about { z in f : NTH(1,z) in B }; they are still stated as
    ;; axioms here, and demoting them is open work.
    (declare-named-only! 'app-graph
      "left-hand side is a bare application: as a live rewrite it fires on every application in every goal")
    (add-axiom! th 'app-graph
      '(FORALL fn_ (FORALL arg_
          (== (fn_ arg_) (IOTA val_ (IN (LIST arg_ val_) fn_))))))

    ;; -------------------------------------------------------------------
    ;; A FUNCTION IS EXACTLY ITS GRAPH -- the "no junk" half.
    ;;
    ;;   fun-no-junk:  f in FUN(A)  =>
    ;;                 forall z. (z in f  <=>  exists x,y. z = LIST(x,y)
    ;;                                          and x in A and (f x) = y)
    ;;
    ;; app-graph (above) constrains APPLICATION in terms of membership; it says
    ;; nothing about members of f that are NOT pairs.  Without this axiom,
    ;; f and f union {c} (c not a pair) have the same pairs, hence the same
    ;; application everywhere, yet are distinct by class-extensionality -- so
    ;; fun-domain-extensionality is INDEPENDENT of app-graph alone.  This is the
    ;; missing half, and with it fun-domain-extensionality is proved (2026-12-15,
    ;; theorem-library/fun-ext-from-graph.scm).  Foundational decision, 2026-07-28.
    ;;
    ;; GUARDED, and unlike app-graph it MUST be.  Unguarded it would read "every
    ;; class is a set of ordered pairs", which is false of NN, of ORD, of every
    ;; ordinary set.  It can only be asserted of something already known to be a
    ;; function.
    ;;
    ;; The guard is `IN f (FUN A)', NOT `IS-FUN f'.  is-fun-def (below) requires
    ;; a SET domain, so an IS-FUN guard would deliver only the set-domain half
    ;; and would not cover a function whose domain is a proper class -- nor match
    ;; the hypothesis of fun-domain-extensionality, which carries no sethood.
    ;;
    ;; NAMED-ONLY: the left-hand side of the IFF is `(IN z f)' with both sides
    ;; schema variables, so as a live macete it would rewrite every membership
    ;; formula in every goal about a function into an existential.
    (declare-named-only! 'fun-no-junk
      "left-hand side is a bare membership: as a live rewrite it fires on every IN in any goal about a function")
    (add-axiom! th 'fun-no-junk
      '(FORALL A (FORALL f
          (IMPLIES (IN f (FUN A))
            (FORALL z
              (IFF (IN z f)
                   (FORSOME x (FORSOME y
                     (AND (= z (LIST x y))
                          (AND (IN x A) (= (f x) y)))))))))))

    ;; FUN(A,B) sethood: the "if" half only.
    ;;
    ;; Until 2026-11-20 this was an IFF, (IN (FUN A B) SET) iff (IN A SET) and (IN B SET).
    ;; Its "only if" half is FALSE in every model of NBG (K1ARG2 finding K1-6):
    ;; FUN(EMPTY-SET, ORD) = {EMPTY-SET} is a set and ORD is not, and FUN(ORD, B) is
    ;; empty for every B because a set function has a set domain.  From the IFF the
    ;; kernel proved FALSITY modulo 0 from the empty context.  The name is kept so that
    ;; every citer (all of which used the "if" direction) keeps its citation; `mac' of
    ;; it BACKCHAINS (interactive.scm, *backchain-macetes*).  The true converses are
    ;; theorems: fun-domain-in-set (FUN(A,B) inhabited => A in SET) and
    ;; fun-set-converse (A a set, A inhabited, FUN(A,B) a set => B in SET),
    ;; theorem-library/set-iff-converses.scm.
    (add-axiom! th 'fun-set-iff
      '(FORALL A (FORALL B
          (IMPLIES (AND (IN A SET) (IN B SET))
                   (IN (FUN A B) SET)))))

    ;; f ∈ FUN(A,B) and A is a set ⟹ f is a set
    (add-axiom! th 'fun-elements-are-sets
      '(FORALL A (FORALL B (FORALL f
          (IMPLIES (AND (IN f (FUN A B)) (IN A SET))
                   (IN f SET))))))

    ;; f ∈ FUN(A) and A is a set ⟹ f is a set
    (add-axiom! th 'fun-domain-elements-are-sets
      '(FORALL A (FORALL f
          (IMPLIES (AND (IN f (FUN A)) (IN A SET))
                   (IN f SET)))))

    ;; f(x) is defined iff x ∈ A, when f ∈ FUN(A).
    ;; Recall VNB equality is partial: (= t t) is the definedness predicate
    ;; for the term t.  So `(= (f x) (f x))` reads "f(x) is defined", and
    ;; the iff says: f's domain is exactly A.  This also makes the domain
    ;; recoverable from f: see DOM(f) below.
    (add-axiom! th 'fun-domain-apply-def
      '(FORALL A (FORALL f (FORALL x
          (IMPLIES (IN f (FUN A))
                   (IFF (= (f x) (f x))
                        (IN x A)))))))

    ;; Extensionality: functions in FUN(A) are equal iff they agree on all of A.
    ;; CHAINED implications, not a conjunction.  Until 2026-07-28 the antecedent
    ;; was a FLAT three-conjunct AND -- (AND a b c), length four.  make-wff
    ;; rejects that ("connective arity"), but add-axiom! installs without
    ;; validating, so it sat in the theorem table looking healthy while the
    ;; kernel read it with binary-left/right and saw only the first two
    ;; conjuncts.  The dropped one was the agreement hypothesis, leaving the
    ;; axiom reading "any two functions with the same domain are equal".
    ;; `connective-arity-audit' (audit.scm) is now a hard gate against the class.
    ;; Chained antecedents are also what `fact' wants: it detaches them one at a
    ;; time and will not split a conjunction.
    ;;
    ;; NO LONGER AN AXIOM (2026-12-15): fun-domain-extensionality is proved, with the
    ;; same name and statement, in theorem-library/fun-ext-from-graph.scm, the first
    ;; proof file after the kit.  Nothing that loads before that file may cite it.

    ;; FUN(A,B) is exactly those functions in FUN(A) whose values lie in B
    (add-axiom! th 'fun-codomain-iff
      '(FORALL A (FORALL B (FORALL f
          (IFF (IN f (FUN A B))
               (AND (IN f (FUN A))
                    (FORALL x (IMPLIES (IN x A) (IN (f x) B)))))))))

    ;; -------------------------------------------------------------------
    ;; IS-FUN(f) and DOM(f).
    ;;
    ;; IS-FUN(f): "f is a function" -- there exists a set A with f in FUN(A).
    ;; The strengthened fun-domain-apply-def (iff form) makes such an A
    ;; uniquely determined by f, justifying the term "the" domain.
    ;;
    ;; DOM(f): the domain of f as a class.  Characterised by membership:
    ;; x in DOM(f) iff x is a set and f(x) is a set.  Until 2026-10-01 the
    ;; second conjunct was (= (f x) (f x)), definedness under the VNB
    ;; partial-equality convention; the user changed it to (IN (f x) SET)
    ;; (docs/decisions-pending-2026-10-01.md, item 1).  On a class of pairs
    ;; the two readings agree -- f(x) is defined exactly when a unique set y
    ;; has <x, y> in f, and that y is a set -- and since functoids are
    ;; outside the range of quantification (2026-10-01) there is no other f.
    ;; The repaired image axiom (injection.scm, `w in SET') asks for the
    ;; sethood of f(a) and the kernel has no rule from "defined" to "a set",
    ;; so `range-membership' (rake-compose-typing.scm) needs this form.
    ;; When f in FUN(A) we have x in DOM(f) iff x in A
    ;; (dom-fun-membership); the class equality DOM(f) = A is a consequence
    ;; modulo class extensionality, which is not an axiom of VNB.

    (add-axiom! th 'is-fun-def
      '(FORALL f
          (IFF (IS-FUN f)
               (FORSOME A (AND (IN A SET) (IN f (FUN A)))))))

    (add-axiom! th 'dom-membership
      '(FORALL f (FORALL x
          (IFF (IN x (DOM f))
               (AND (IN x SET) (IN (f x) SET))))))

    ;; Membership-level agreement between DOM(f) and the FUN-witness A.
    ;; DERIVED from dom-membership + fun-domain-apply-def (iff form) +
    ;; membership-implies-sethood; stated as an axiom for convenience.
    (add-axiom! th 'dom-fun-membership
      '(FORALL A (FORALL f
          (IMPLIES (IN f (FUN A))
                   (FORALL x (IFF (IN x (DOM f)) (IN x A)))))))

    ;; When A is a set, DOM(f) is a set (a subclass of A, by separation)
    ;; and DOM(f) = A as sets, by extensionality.  Stated as one axiom
    ;; for convenience.
    (add-axiom! th 'dom-of-fun
      '(FORALL A (FORALL f
          (IMPLIES (AND (IN f (FUN A)) (IN A SET))
                   (AND (IN (DOM f) SET) (= (DOM f) A))))))

    ;; -------------------------------------------------------------------
    ;; RES(f, B): the restriction of f to B.
    ;;
    ;; Defined whenever f and B are -- bongo-style.  Typed-in-FUN(B) only
    ;; when f is a function and B is a subset of f's domain.  Outside that
    ;; case RES(f, B) exists as a term but carries no typing guarantees.
    ;;
    ;; Semantically:  RES(f, B) = lambda x in B. f(x)
    ;; (Cannot be written symbolically as VNB-LAMBDA because the raw
    ;; S-expression form does not carry a domain; we characterise RES
    ;; axiomatically instead.)

    (add-axiom! th 'res-typing
      '(FORALL A
          (FORALL B
              (FORALL f
                  (IMPLIES (AND (IN f (FUN A)) (SUBSET B A))
                           (IN (RES f B) (FUN B)))))))

    (add-axiom! th 'res-apply
      '(FORALL A
          (FORALL B
              (FORALL f
                  (FORALL x
                      (IMPLIES (AND (IN f (FUN A)) (AND (SUBSET B A) (IN x B)))
                               (= ((RES f B) x) (f x))))))))

    ;; DERIVED (from res-typing + res-apply + fun-codomain-iff):
    ;; restriction preserves codomain.
    (add-axiom! th 'res-codomain
      '(FORALL A
          (FORALL B
              (FORALL C
                  (FORALL f
                      (IMPLIES (AND (IN f (FUN A C)) (SUBSET B A))
                               (IN (RES f B) (FUN B C))))))))

    ;; -------------------------------------------------------------------
    ;; PARTIAL-FUN: partial functions.
    ;;
    ;; A partial function on A is a (total) function defined on some
    ;; subset of A.  Two forms:
    ;;   (PARTIAL-FUN A)    -- domain bounded by A, codomain unconstrained;
    ;;                         generally a proper class (codomains arbitrary).
    ;;   (PARTIAL-FUN A C)  -- codomain fixed; a set when A, C are sets.
    ;;
    ;; Sethood of the binary form is stated as an axiom for now; it is
    ;; derivable using the BIG-UNION binder (the family
    ;; {FUN(B, C) : B in POWER(A)} is set-indexed and each member is a
    ;; set), but the derivation has not been carried out as a proof.

    (add-axiom! th 'partial-fun-membership
      '(FORALL A
          (FORALL f
              (IFF (IN f (PARTIAL-FUN A))
                   (FORSOME B (AND (IN B (POWER A)) (IN f (FUN B))))))))

    (add-axiom! th 'partial-fun-binary-membership
      '(FORALL A
          (FORALL C
              (FORALL f
                  (IFF (IN f (PARTIAL-FUN A C))
                       (FORSOME B (AND (IN B (POWER A)) (IN f (FUN B C)))))))))

    (add-axiom! th 'partial-fun-binary-sethood
      '(FORALL A
          (FORALL C
              (IMPLIES (AND (IN A SET) (IN C SET))
                       (IN (PARTIAL-FUN A C) SET)))))

    ;; CARTESIAN(A,B) sethood: the "if" half only.
    ;;
    ;; Until 2026-11-20 this was an IFF.  Its "only if" half is FALSE in every model
    ;; of NBG (K1ARG2 finding K1-5): CARTESIAN(EMPTY-SET, ORD) is empty, hence a set,
    ;; and ORD is not; the kernel proved FALSITY modulo 0 from it.  Name kept, `mac'
    ;; backchains, as for fun-set-iff above.  The true converses (each factor is a set
    ;; when the product is a set and the OTHER factor is inhabited) are the theorems
    ;; cartesian-set-converse-1 / -2, theorem-library/set-iff-converses.scm.
    (add-axiom! th 'cartesian-set-iff
      '(FORALL A (FORALL B
          (IMPLIES (AND (IN A SET) (IN B SET))
                   (IN (CARTESIAN A B) SET)))))

    ;; TUPLES(A) is the class of all finite sequences of elements from A.
    ;; TUPLES(A) is a set when A is a set.
    (add-axiom! th 'tuples-sethood
      '(FORALL A (IMPLIES (IN A SET) (IN (TUPLES A) SET))))

    ;; -------------------------------------------------------------------
    ;; MAKE-SET: the set of elements of a tuple.
    ;;   make-set-membership:
    ;;     x ∈ make-set(L) ↔ x ∈ SET ∧ ∃ i ∈ NN. 1 ≤ i ∧ i ≤ length(L) ∧ nth(i, L) = x
    ;;   The 1 ≤ i ≤ length(L) bounds are essential.  nth out-of-range is
    ;;   unspecified in the intended model; without the bounds, an
    ;;   unspecified value would be a member of every make-set.
    ;;   make-set-sethood:    L ∈ TUPLES(A) ∧ A ∈ SET → make-set(L) ∈ SET
    ;;   make-set-empty:      make-set([]) = EMPTY-SET
    ;;
    ;; THE (IN x SET) CONJUNCT IS A SOUNDNESS REPAIR, 2026-08-13, and it is the
    ;; same one `pairing-membership' (above) carries and for the same reason --
    ;; MAKE-SET had simply been missed.  {a,b} is surface sugar for
    ;; (MAKE-SET (LIST a b)), so this is the form a USER writes, and without the
    ;; conjunct the theory was INCONSISTENT, in eight lines and with no asserted
    ;; step: instantiate the iff at x := ORD, L := (LIST ORD ORD), take i := 1,
    ;; reduce (NTH 1 (LIST ORD ORD)) to ORD (nth-r, sound and unguarded -- a
    ;; literal LIST is a total spine), close (= ORD ORD) by `rfl' (ORD is a
    ;; symbol, hence term-self-defined?), and read off ORD ∈ make-set(...);
    ;; then `membership-implies-sethood' gives ORD ∈ SET against burali-forti.
    ;; The corpus entry is in test-suite-negative.scm; the probe that found it
    ;; is scratchpad/makeset-class-probe.scm.
    ;;
    ;; The conjunct, rather than a guard on L, keeps MAKE-SET TOTAL over classes
    ;; (the policy stated for UNION/INTERSECTION below) and gives the standard
    ;; NBG reading: a proper class is a member of nothing, so {ORD, ORD} is
    ;; EMPTY-SET rather than an uninterpreted term.  It is also literally the
    ;; shape of `power-set-membership', six lines down.  Nothing in the tree
    ;; cites this axiom, so the repair moved no call site.

    (add-axiom! th 'make-set-membership
      '(FORALL x (FORALL L
          (IFF (IN x (MAKE-SET L))
               (AND (IN x SET)
                    (FORSOME i (AND (IN i NN)
                               (AND (<= 1 i)
                               (AND (<= i (LENGTH L))
                                    (= (NTH i L) x))))))))))

    (add-axiom! th 'make-set-sethood
      '(FORALL A (FORALL L
          (IMPLIES (AND (IN L (TUPLES A)) (IN A SET))
                   (IN (MAKE-SET L) SET)))))

    (add-axiom! th 'make-set-empty
      '(= (MAKE-SET (LIST)) EMPTY-SET))

    ;; -------------------------------------------------------------------
    ;; LENGTH: the number of elements in a tuple.
    ;;   length-of-empty: length([]) = 0
    ;;   length-in-nn:    L ∈ TUPLES(A) → length(L) ∈ NN
    ;;   nth-in-range:    L ∈ TUPLES(A) ∧ 1 ≤ i ≤ length(L) → nth(i,L) ∈ A
    ;; The recursive characterization of length is NO LONGER PENDING (2026-08-13):
    ;; structure-library/list-recursion.scm supplies the CONS constructor and
    ;; `length-cons' (length(cons(x,L)) = succ(length(L))), together with the two
    ;; GENERATION axioms -- a tuple of length 0 is [], a tuple of length succ n is
    ;; a CONS -- and theorem-library/tuples-induction.scm PROVES list induction
    ;; from them by induction on the length.  So the induction principle is a
    ;; theorem in class form, like `nn-induction', not a schema-level primitive.
    ;; These three axioms stay: they are what the constructor is characterised
    ;; against, and length-in-nn / nth-in-range guard TUPLES(A) membership, which
    ;; the recursion does not replace.

    (add-axiom! th 'length-of-empty
      '(= (LENGTH (LIST)) 0))

    ;; GENERALISED 2026-08-11 (the user's call), from `L ∈ TUPLES(SET)' to
    ;; `L ∈ TUPLES(A)' for any A.  A tuple is a finite sequence and its length is
    ;; a natural number whatever it is a sequence of; the SET guard bound nothing
    ;; and cost a bridge nobody could build -- from `Q ∈ TUPLES(TUPLES X)', which
    ;; is what matrix-membership gives, reaching TUPLES(SET) needs both
    ;; "every member of a class is a set" and monotonicity of TUPLES, and the
    ;; library has neither as a citable fact.  Note `nth-in-range' immediately
    ;; below was ALREADY stated over TUPLES(A): the old guard here was an
    ;; inconsistency between two neighbouring axioms about the same constructor,
    ;; not a considered restriction.  No axiom is added -- one is weakened --
    ;; and nothing in the tree cited the old form, so no call site moved.
    (add-axiom! th 'length-in-nn
      '(FORALL A (FORALL L (IMPLIES (IN L (TUPLES A)) (IN (LENGTH L) NN)))))

    (add-axiom! th 'nth-in-range
      '(FORALL A (FORALL i (FORALL L
          (IMPLIES (AND (IN i NN) (AND (IN L (TUPLES A)) (AND (<= 1 i) (<= i (LENGTH L)))))
                   (IN (NTH i L) A))))))

    ;; tuple-members-are-sets -- a TRIPWIRE (the user's decision, 2026-10-01;
    ;; docs/decisions-pending-2026-10-01.md, item 2).  A tuple that is a member
    ;; of anything has set components: the sentence every reduction of ordered
    ;; pairs supplies and the primitive constructor LIST does not.  For a
    ;; non-tuple L, LENGTH(L) denotes junk, (<= k (LENGTH L)) is false under
    ;; strict atoms, and the axiom is vacuous.
    ;;
    ;; THE CLAIM THE STAMP MAKES (`primitive', like the rest of this theory):
    ;; no member of a class is a tuple with a proper class in a component.
    ;; Nothing cites it.  The two doors that once manufactured [0, SET] in C
    ;; (a functoid instantiated in app-graph; beta on a class-valued body) were
    ;; closed in the kernel on 2026-10-01; should a future door open again,
    ;; this axiom turns such a pair into FALSITY in two steps (`nth-r', then
    ;; SET in SET against Burali-Forti) instead of leaving it inert.
    (add-axiom! th 'tuple-members-are-sets
      '(FORALL L (FORALL c (FORALL k
          (IMPLIES (IN k NN)
            (IMPLIES (IN L c)
              (IMPLIES (AND (<= 1 k) (<= k (LENGTH L)))
                       (IN (NTH k L) SET))))))))

    ;; -------------------------------------------------------------------
    ;; UNION, INTERSECTION, COMPLEMENT-IN are total over classes -- they
    ;; are defined whether or not their arguments are sets.  We axiomatise:
    ;;   (a) membership iff (binary form: characterises the operation
    ;;       semantically; n-ary uses the kernel rules pi-union-intro/elim
    ;;       and pi-intersection-intro/elim, which already accept any arity)
    ;;   (b) sethood closure (binary; n-ary follows by induction).
    ;; COMPLEMENT-IN is the relative complement A \ B (REVIEW.md D-6).
    ;; B need not be a set; A \ B is a set when A is a set since A\B ⊆ A.

    (add-axiom! th 'union-set-closure
      '(FORALL A (FORALL B
          (IMPLIES (AND (IN A SET) (IN B SET))
                   (IN (UNION A B) SET)))))

    (add-axiom! th 'union-membership
      '(FORALL A (FORALL B (FORALL x
          (IFF (IN x (UNION A B))
               (OR (IN x A) (IN x B)))))))

    (add-axiom! th 'intersection-set-closure
      '(FORALL A (FORALL B
          (IMPLIES (OR (IN A SET) (IN B SET))
                   (IN (INTERSECTION A B) SET)))))

    (add-axiom! th 'intersection-membership
      '(FORALL A (FORALL B (FORALL x
          (IFF (IN x (INTERSECTION A B))
               (AND (IN x A) (IN x B)))))))

    ;; Variadic decomposition rewrites for UNION and INTERSECTION.  Each is
    ;; the n-ary generalization of the binary *-membership axiom above;
    ;; together with the kernel rules pi-{union,intersection}-{intro,elim}!
    ;; they let proofs treat membership in an n-ary join/meet as a flat
    ;; disjunction/conjunction in one step instead of n-1 binary peels.
    ;; The RESTVAR/SPLICE forms are recognised by the macete engine; see
    ;; macetes.scm.

    (add-axiom! th 'union-decompose
      '(FORALL x (FORALL AS
          (IFF (IN x (UNION (RESTVAR AS)))
               (SPLICE OR e AS (IN x e))))))

    (add-axiom! th 'intersection-decompose
      '(FORALL x (FORALL AS
          (IFF (IN x (INTERSECTION (RESTVAR AS)))
               (SPLICE AND e AS (IN x e))))))

    ;; cartesian-decompose is a procedural macete (see below), not an
    ;; axiom: its replacement introduces n FORSOME-bound fresh variables
    ;; per invocation, which cannot be expressed as a static template.
    ;; Semantically it is the axiom schema
    ;;   x ∈ CARTESIAN(A_1, ..., A_n)  ↔  ∃a_1 ∈ A_1. ... ∃a_n ∈ A_n.
    ;;                                         x = [a_1, ..., a_n]
    ;; one instance per arity n ≥ 1.

    (add-axiom! th 'complement-in-set-closure
      '(FORALL A (FORALL B
          (IMPLIES (IN A SET)
                   (IN (COMPLEMENT-IN A B) SET)))))

    (add-axiom! th 'complement-in-membership
      '(FORALL A (FORALL B (FORALL x
          (IFF (IN x (COMPLEMENT-IN A B))
               (AND (IN x A) (NOT (IN x B))))))))

    ;; SET and ORD are primitive class constants
    (add-constant! th 'SET 'SET)
    (add-constant! th 'ORD 'ORD)

    th))

;;; -----------------------------------------------------------------------
;;; Global current theory (can be rebound)

(define *library*
  (fluid-let ((*current-provenance* 'primitive))
    (make-vnb-base-library)))

;;; Install IS-SET predicate: (IS-SET x) <-> (IN x SET)
(def-predicate 'IS-SET 'SET)

;;; Install IS-ORD predicate: (IS-ORD x) <-> (IN x ORD)
(def-predicate 'IS-ORD 'ORD)

;;; There is ONE theory.  `(library-current)' is kept only so that old scripts still load; new
;;; code names no theory at all: `support', `warrant!', `def-predicate', `qed' take none.
(define (library-current) *library*)

;;; -----------------------------------------------------------------------
;;; rewrite-by-proc: top-down walker driving procedural macetes.
;;;
;;; (proc expr bvars) is called at every position.  If it returns a
;;; non-#f new expression, that is the rewrite for that position (and the
;;; walker does not descend further into it).  Otherwise the walker
;;; descends through propositional connectives and binders, threading the
;;; in-scope bound-variable list so the proc can pass it to fresh-var.
;;; Stops at atoms, term-forming heads, and any pair whose head is not
;;; recognised below.

(define (rewrite-by-proc proc expr)
  (rewrite-by-proc/bv proc expr '()))

(define (rewrite-by-proc/bv proc expr bvars)
  (let ((top (proc expr bvars)))
    (cond
      (top top)
      ((not (pair? expr)) expr)
      (else
       (case (car expr)
         ;; NB this is a `case' DATUM LIST -- four symbols compared by eqv? --
         ;; not a formula.  Binarising it to (AND OR (AND IMPLIES IFF)) buries
         ;; IMPLIES and IFF inside a sublist that no symbol can ever match, and
         ;; the walker silently stops descending through them.  Fixed 2026-07-29.
         ((AND OR IMPLIES IFF)
          (let ((l (rewrite-by-proc/bv proc (cadr  expr) bvars))
                (r (rewrite-by-proc/bv proc (caddr expr) bvars)))
            (if (and (eq? l (cadr expr)) (eq? r (caddr expr)))
                expr
                (list (car expr) l r))))
         ((NOT)
          (let ((r (rewrite-by-proc/bv proc (cadr expr) bvars)))
            (if (eq? r (cadr expr)) expr (list 'NOT r))))
         ((FORALL FORSOME IOTA)
          (let* ((bv   (cadr  expr))
                 (body (caddr expr))
                 (r    (rewrite-by-proc/bv proc body (cons bv bvars))))
            (if (eq? r body) expr (list (car expr) bv r))))
         ((SEP)
          ;; (SEP bv A p): A is outer scope; p is under bv.
          (let* ((bv (cadr   expr))
                 (A  (caddr  expr))
                 (p  (cadddr expr))
                 (rA (rewrite-by-proc/bv proc A bvars))
                 (rp (rewrite-by-proc/bv proc p (cons bv bvars))))
            (if (and (eq? rA A) (eq? rp p))
                expr
                `(SEP ,bv ,rA ,rp))))
         ((COMP)
          (let* ((bv (cadr  expr))
                 (p  (caddr expr))
                 (rp (rewrite-by-proc/bv proc p (cons bv bvars))))
            (if (eq? rp p) expr `(COMP ,bv ,rp))))
         ((VNB-LAMBDA)
          ;; (VNB-LAMBDA bind-spec A body): A is OUTSIDE the binder, so it is
          ;; rewritten with the ambient bvars, the body with the extended set.
          (let* ((bind-spec (cadr   expr))
                 (dom       (caddr  expr))
                 (body      (cadddr expr))
                 (new-bvars (vnb-lambda-bvars bind-spec))
                 (rd        (rewrite-by-proc/bv proc dom bvars))
                 (r         (rewrite-by-proc/bv proc body
                                                (append new-bvars bvars))))
            (if (and (eq? r body) (eq? rd dom))
                expr
                `(VNB-LAMBDA ,bind-spec ,rd ,r))))
         (else expr))))))

;;; -----------------------------------------------------------------------
;;; cartesian-decompose: procedural macete.
;;;
;;; Rewrites (IN x (CARTESIAN A_1 ... A_n)) at any position reached by
;;; descending through propositional connectives and binders, into the
;;; nested existential chain
;;;
;;;   (FORSOME a_1 (AND (IN a_1 A_1)
;;;     ... (FORSOME a_n (AND (IN a_n A_n) (= x (LIST a_1 ... a_n)))) ...))
;;;
;;; with each a_i fresh w.r.t. x, all A_j, surrounding bound vars, and
;;; previously-generated a_k.

(define (build-cartesian-witness x classes #!optional bvars)
  (let* ((bvars      (if (default-object? bvars) '() bvars))
         (avoid-base (append bvars (cons x classes)))
         (fresh-names
          (let collect ((cs classes) (used '()))
            (cond
              ((null? cs) (reverse used))
              (else
               (collect (cdr cs)
                        (cons (apply fresh-var 'a
                                     (append used avoid-base))
                              used)))))))
    (let nest ((vars fresh-names) (cs classes))
      (cond
        ((null? vars)
         `(= ,x (LIST ,@fresh-names)))
        (else
         `(FORSOME ,(car vars)
            (AND (IN ,(car vars) ,(car cs))
                 ,(nest (cdr vars) (cdr cs)))))))))

(define (cartesian-decompose-fire expr bvars)
  (and (pair? expr) (eq? (car expr) 'IN)
       (let ((x    (cadr  expr))
             (prod (caddr expr)))
         (and (pair? prod) (eq? (car prod) 'CARTESIAN)
              (let ((classes (cdr prod)))
                (and (pair? classes)
                     (build-cartesian-witness x classes bvars)))))))

(install-macete!
  'cartesian-decompose
  (lambda (sqn)
    (let* ((asms (sequent-node-assumptions sqn))
           (goal (sequent-node-assertion   sqn))
           (g    (wff-formula goal))
           (dg   (sqn-dg sqn))
           (new  (rewrite-by-proc cartesian-decompose-fire g)))
      (cond
        ((alpha-equiv? new g) #f)
        (else
         (dg-apply-rule! dg 'cartesian-decompose
           (list (make-sequent asms (wff-child goal new)))
           sqn))))))

;;; CARTESIAN-DECOMPOSE IS FOUNDATIONAL, and is installed as such.
;;;
;;; It IS the membership schema of the cartesian product -- x in
;;; CARTESIAN(A_1,...,A_n) iff x = [a_1,...,a_n] with each a_i in A_i -- stated
;;; in prose above and implemented as a procedural macete because the fresh
;;; existential witnesses cannot be written as a static template.  A static
;;; axiom is not available to it, so a proof that cites it cited a name with no
;;; entry anywhere and the ledger charged it as an unwarranted leaf: 89 bills
;;; named it.  Stamped `primitive' (proof-debt.scm:12, the trusted-base tier
;;; that contributes {} to every bill), on the same shelf as the base theory
;;; here, the ordinal axioms (ordinals.scm) and replacement (injection.scm).
;;; User's decision, 2026-09-15.
;;;
;;; THE CLAIM THE STAMP MAKES, written down because a `primitive' fact is
;;; invisible to the debt ledger: that a member of a cartesian product IS a
;;; tuple of members, i.e. that CARTESIAN means what its membership schema says.
;;; The test CLAUDE.md sets for the shelf is whether a mathematician would
;;; answer "because that is what a product is"; here they would.  It is NOT a
;;; `warrant!' -- a warrant moves a fact from `none' to `well-known', a better
;;; tier of DEBT; `primitive' says it is not debt.  The retired warrant (in
;;; theorem-library/founder-warrants.scm) said as much in its own words: "part
;;; of the base theory in everything but its provenance stamp".
(register-provenance! 'cartesian-decompose 'primitive)

;;; -----------------------------------------------------------------------
;;; tuple-equality-decompose: procedural macete.
;;;
;;; Rewrites (= (LIST a_1 ... a_n) (LIST b_1 ... b_n)) to the conjunction
;;;   (AND (= a_1 b_1) (AND (= a_2 b_2) ... (= a_n b_n)))
;;; when both sides are LIST forms of equal length n.  Doesn't fire when
;;; lengths differ — that's a separate fact (two distinct-length tuples
;;; cannot be equal) and isn't this macete's job.  n=0 → TRUTH; n=1 →
;;; just (= a_1 b_1).  Bvars unused (no fresh vars needed).
;;;
;;; Procedural rather than declarative because the parallel rest-vars and
;;; zip-aware splice needed to express this in the macete engine would be
;;; more general infrastructure than warranted by one macete.

(define (build-tuple-equality as bs)
  (cond
    ((null? as)        'TRUTH)
    ((null? (cdr as))  `(= ,(car as) ,(car bs)))
    (else
     ;; NB the recursive tail is already a well-formed formula -- a single
     ;; conjunct at the base case, a binary AND above it.  Wrapping it in a
     ;; further (AND ...) makes a UNARY AND, which the kernel, reading AND
     ;; binarily, has no right operand for.  Collateral from the
     ;; connective-arity binarisation pass; fixed 2026-07-29.
     `(AND (= ,(car as) ,(car bs))
           ,(build-tuple-equality (cdr as) (cdr bs))))))

(define (tuple-equality-decompose-fire expr bvars)
  (and (pair? expr) (eq? (car expr) '=)
       (let ((lhs (cadr expr)) (rhs (caddr expr)))
         (and (pair? lhs) (eq? (car lhs) 'LIST)
              (pair? rhs) (eq? (car rhs) 'LIST)
              (let ((as (cdr lhs)) (bs (cdr rhs)))
                (and (= (length as) (length bs))
                     (build-tuple-equality as bs)))))))

;;; LIST DEFINEDNESS (2026-10-12, repair R4; the user's decision of 2026-10-12).  A literal list
;;; denotes exactly when every component is a set (the list doctrine, 2026-10-01), and `=' is
;;; strict: [a1..an] = [b1..bn] is false when either list fails to denote, while the conjunction of
;;; the component equations need not be ([SET] = [SET] decomposed to SET = SET, which is true, so
;;; the macete proved [SET] = [SET]; META-4 report s.5.4).  The decomposition is an equivalence
;;; where BOTH lists denote.  So each list must be certified by `pi--defined?' in the LOCAL context
;;; of the position, or the rule OWES  Gamma |- L = L  for it (Gamma the conclusion's context), as
;;; `forall-elim' owes  t = t.  The local context and the binder reading are those of the list
;;; reductions (primitive-inferences.scm, `pi--reduce-lists'): formulas mentioning a variable bound
;;; on the path are dropped, an IMPLIES antecedent reaches its consequent, the domain membership of
;;; a SEP / VNB-LAMBDA binder reaches its body (`pi--binder-domain-scope'), and an equation whose
;;; uncertified list mentions a variable bound on the path is NOT decomposed (its owed sequent would
;;; be stated where that variable is free).  The positions are those `rewrite-by-proc' reaches
;;; (connectives and the binders FORALL FORSOME IOTA COMP SEP VNB-LAMBDA), unchanged.
;;; Returns (NEW-GOAL . OWED-LISTS).
(define (tuple-equality-decompose-walk g asms)
  (let ((root (map wff-formula asms))
        (owed '()))
    (define (mentions-any? vs e)
      (and (pair? vs)
           (let ((fvs (free-vars e)))
             (let loop ((vs vs))
               (and (pair? vs) (or (and (memq (car vs) fvs) #t) (loop (cdr vs))))))))
    (define (drop-shadowed vs ctx)
      (if (null? vs) ctx (filter (lambda (f) (not (mentions-any? vs f))) ctx)))
    (define (certified? L ctx)
      (pi--defined? (if (eq? ctx root)
                        asms
                        (map (lambda (f) (%%make-concrete-wff f #f #f)) ctx))
                    L 0))
    (define (walk e ctx bvs)
      (let ((top (tuple-equality-decompose-fire e bvs)))
        (cond
          (top
           (let* ((Ls (list (cadr e) (caddr e)))
                  (unc (filter (lambda (L) (not (certified? L ctx))) Ls)))
             (if (any (lambda (L) (mentions-any? bvs L)) unc)
                 e                                       ; left standing (see above)
                 (begin
                   (for-each (lambda (L) (if (not (member L owed)) (set! owed (cons L owed))))
                             unc)
                   top))))
          ((not (pair? e)) e)
          (else
           (case (car e)
             ((AND OR IFF)
              (list (car e) (walk (cadr e) ctx bvs) (walk (caddr e) ctx bvs)))
             ((IMPLIES)
              (list 'IMPLIES (walk (cadr e) ctx bvs)
                    (walk (caddr e) (append (pi--and-conjuncts (cadr e)) ctx) bvs)))
             ((NOT) (list 'NOT (walk (cadr e) ctx bvs)))
             ((FORALL FORSOME IOTA COMP)
              (let ((vs (list (cadr e))))
                (list (car e) (cadr e) (walk (caddr e) (drop-shadowed vs ctx) (append vs bvs)))))
             ((SEP)
              (let ((vs (list (cadr e))))
                (list 'SEP (cadr e) (walk (caddr e) ctx bvs)
                      (walk (cadddr e)
                            (append (pi--binder-domain-scope (cadr e) (caddr e))
                                    (drop-shadowed vs ctx))
                            (append vs bvs)))))
             ((VNB-LAMBDA)
              (let ((vs (vnb-lambda-bvars (cadr e))))
                (list 'VNB-LAMBDA (cadr e) (walk (caddr e) ctx bvs)
                      (walk (cadddr e)
                            (append (pi--binder-domain-scope (cadr e) (caddr e))
                                    (drop-shadowed vs ctx))
                            (append vs bvs)))))
             (else e))))))
    (let ((new (walk g root '())))
      (cons new (reverse owed)))))
;;; BIG-UNION is not descended into, as `rewrite-by-proc' does not; declared so that the binder
;;; audit sees the walker's claim.
(declare-binder-walker! 'tuple-equality-decompose-walk
                        '(FORALL FORSOME IOTA COMP SEP VNB-LAMBDA BIG-UNION))

(install-macete!
  'tuple-equality-decompose
  (lambda (sqn)
    (let* ((asms (sequent-node-assumptions sqn))
           (goal (sequent-node-assertion   sqn))
           (g    (wff-formula goal))
           (dg   (sqn-dg sqn))
           (r    (tuple-equality-decompose-walk g asms))
           (new  (car r)))
      (cond
        ((alpha-equiv? new g) #f)
        (else
         (pi--note-owed-all!
          (dg-apply-rule! dg 'tuple-equality-decompose
            (cons (make-sequent asms (wff-child goal new))
                  (map (lambda (L) (make-sequent asms (wff-child goal (list '= L L))))
                       (cdr r)))
            sqn)))))))

;;; Stamped `primitive' by the user's decision, 2026-10-13 (one fact, on the shelf beside
;;; cartesian-decompose).  Before it, the macete was an asserted name with no warrant and every
;;; proof using it billed {tuple-equality-decompose} [trust: none].
;;;
;;; THE CLAIM THE STAMP MAKES: two literal lists that BOTH DENOTE are equal iff they have the same
;;; length and are equal component by component -- tuple extensionality, the core's `tuple-eq'
;;; schema with its definedness premise (docs/meta-k2-admissibility-2026-10-08.md s.4.6).  The
;;; claim covers only the rule as repaired above: each list the certificate does not accept is
;;; OWED as  L = L , so the rewrite never asserts that an uncertified list denotes.
(register-provenance! 'tuple-equality-decompose 'primitive)

;;; -----------------------------------------------------------------------
;;; Notation -- the ENGLISH of these predicates, declared beside their
;;; definitions and read by wff->english / the proof reader (operators.scm).
;;; A def-predicate's reading cannot be derived the way a structure's noun can
;;; (noun vs adjective: IS-COMPLETE wants "s is complete", not "s is a complete"),
;;; so it is written here, once, next to what it means.
(notation! 'IS-SET 'kind 'predicate 'arity 1
           'english "$1 is a set")
(notation! 'IS-ORD 'kind 'predicate 'arity 1
           'english "$1 is an ordinal")


;;; ---------------------------------------------------------------------------------------------
;;; DEPRECATED ALIASES (2026-09-25, the user's decision: THERE ARE NO THEORIES, just structures).
;;; The record above is the LIBRARY; the names built on "theory" are kept for one release so that
;;; a script written before the rename still runs, and no file of the tree may use them (the suite
;;; checks).  Remove after one release.
;;; ALL OR NOTHING (expressions.scm): a refused command leaves nothing behind.
(undoable-variable! (lambda () *defined-operators*) (lambda (v) (set! *defined-operators* v)))
(undoable-variable! (lambda () *notations*) (lambda (v) (set! *notations* v)))
(set! add-axiom! (atomic add-axiom!))
(set! add-theorem! (atomic add-theorem!))
(set! add-support! (atomic add-support!))
(set! add-definition! (atomic add-definition!))
(set! def-constant (atomic def-constant))
(set! def-operator (atomic def-operator))
(set! def-notation (atomic def-notation))

(define theory-add-axiom!       add-axiom!)
(define theory-add-theorem!     add-theorem!)
(define theory-add-support!     add-support!)
(define theory-add-constant!    add-constant!)
(define theory-add-definition!  add-definition!)
(define make-theory             make-library)
(define make-vnb-base-theory    make-vnb-base-library)
(define theory-get-theorem      library-get-theorem)
(define current-theory          library-current)

;;; Statements that are gone, and the one to use instead; the messages for an unknown name say it.
(define *replaced-statements*
  '((nary-plus-3 . plus-3-notation) (nary-plus-4 . plus-4-notation) (nary-plus-5 . plus-5-notation)
    (nary-times-3 . times-3-notation) (nary-times-4 . times-4-notation) (nary-times-5 . times-5-notation)
    (nary-minus-2 . binary-minus-def)))
(define (replaced-hint name)
  (let ((r (assq name *replaced-statements*)))
    (if r (string-append " (it was dropped on 2026-12-16; use " (symbol->string (cdr r)) ")") "")))
