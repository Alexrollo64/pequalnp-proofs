import MatchingDialogue

namespace Alexrollo64.MatchingDisjointness
open RectangleEncoding MatchingDialogue

/-- The extra row may use columns selected by x. Every ordinary row has its
diagonal edge and may use the extra column exactly when selected by y. -/
def graphFor {I : Type} [DecidableEq I] (x y : I → Bool) : Option I → Option I → Bool
  | none, none => false
  | none, some j => x j
  | some i, none => y i
  | some i, some j => decide (i=j)

theorem intersects {I : Type} [DecidableEq I] (x y : I → Bool) :
    covers (graphFor x y) ↔ ∃ i, x i = true ∧ y i = true := by
  constructor
  · rintro ⟨f,inj,h⟩
    cases e : f none with
    | none => have := h none; simp [e,graphFor] at this
    | some i =>
      refine ⟨i,by simpa [e,graphFor] using h none,?_⟩
      have hi := h (some i)
      cases w : f (some i) with
      | none => simpa [w,graphFor] using hi
      | some j =>
        have ij : i=j := by simpa [w,graphFor] using hi
        subst j
        have := inj _ _ (e.trans w.symm)
        contradiction
  · rintro ⟨i,hx,hy⟩
    let f : Option I → Option I := Equiv.swap none (some i)
    refine ⟨f,(Equiv.swap none (some i)).injective,?_⟩
    intro a
    cases a with
    | none => simpa [f,graphFor] using hx
    | some j =>
      by_cases eq : j=i
      · subst j; simpa [f,graphFor] using hy
      · simp [f,Equiv.swap_apply_def,eq,graphFor]

def trace : (s : List Turn) → Sender s → Receiver s → List Bool
  | [], _, _ => []
  | .fromBlock :: s,(b,tail),rc => b :: trace s tail (rc b)
  | .toBlock :: s,send,(b,tail) => b :: trace s (send b) tail

theorem length_trace (s : List Turn) (a : Sender s) (b : Receiver s) :
    (trace s a b).length = s.length := by
  induction s with
  | nil => rfl
  | cons t s ih =>
    cases t with
    | fromBlock => obtain ⟨_,_⟩ := a; simp [trace,ih]
    | toBlock => obtain ⟨_,_⟩ := b; simp [trace,ih]

theorem crossing (s : List Turn) (a a' : Sender s) (b b' : Receiver s)
    (same : trace s a b = trace s a' b') : run s a b' = run s a' b' := by
  induction s with
  | nil => rfl
  | cons t s ih =>
    cases t with
    | fromBlock =>
      obtain ⟨u,v⟩ := a
      obtain ⟨u',v'⟩ := a'
      change _ :: _ = _ :: _ at same
      obtain ⟨rfl,tail⟩ := List.cons.inj same
      exact ih v v' _ _ tail
    | toBlock =>
      obtain ⟨u,v⟩ := b
      obtain ⟨u',v'⟩ := b'
      change _ :: _ = _ :: _ at same
      obtain ⟨rfl,tail⟩ := List.cons.inj same
      exact ih _ _ v v' tail

theorem bits_needed {n : ℕ} {s : List Turn} (send : (Fin n → Bool) → Sender s)
    (recv : (Fin n → Bool) → Receiver s)
    (correct : ∀ x y, run s (send x) (recv y) = true ↔ covers (graphFor x y)) :
    n ≤ s.length := by
  let flip (x : Fin n → Bool) := fun j => !(x j)
  let log (x : Fin n → Bool) := trace s (send x) (recv (flip x))
  let key (x : Fin n → Bool) : Fin s.length → Bool := fun i =>
    (log x)[i.val]'(by simp [log,length_trace])
  have no (x : Fin n → Bool) : run s (send x) (recv (flip x)) ≠ true := by
    rw [ne_eq,correct,intersects]
    rintro ⟨j,hx,hy⟩
    simp [flip,hx] at hy
  have inj : Function.Injective key := by
    intro x z eq
    have tr : log x = log z := by
      apply List.ext_getElem
      · simp [log,length_trace]
      · intro i hi _
        exact congrFun eq ⟨i,by simpa [log,length_trace] using hi⟩
    have imp (u v : Fin n → Bool) (hh : log u = log v) (i : Fin n) (hu : u i = true) : v i = true := by
      cases hv : v i with
      | true => rfl
      | false =>
        have accept := (correct u (flip v)).mpr ((intersects _ _).mpr ⟨i,hu,by simp [flip,hv]⟩)
        exact False.elim (no v ((crossing s _ _ _ _ hh) ▸ accept))
    funext i
    exact Bool.eq_iff_iff.mpr ⟨imp x z tr i,imp z x tr.symm i⟩
  have h := Fintype.card_le_of_injective key inj
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  simpa using h

def oneWay (n : ℕ) := List.replicate n Turn.fromBlock

def sendWord : (n : ℕ) → (Fin n → Bool) → Sender (oneWay n)
  | 0,_ => ()
  | n+1,x => (x 0,sendWord n (fun j => x j.succ))

def receiveWord : (n : ℕ) → ((Fin n → Bool) → Bool) → Receiver (oneWay n)
  | 0,judge => judge Fin.elim0
  | n+1,judge => fun bit => receiveWord n (fun tail => judge (Fin.cons bit tail))

theorem delivers (n : ℕ) (x : Fin n → Bool) (judge : (Fin n → Bool) → Bool) :
    run (oneWay n) (sendWord n x) (receiveWord n judge) = judge x := by
  induction n with
  | zero => exact congrArg judge (funext fun i => i.elim0)
  | succ n ih =>
    change run (oneWay n) (sendWord n (fun j => x j.succ)) (receiveWord n (fun tail => judge (Fin.cons (x 0) tail))) = judge x
    rw [ih]
    apply congrArg judge
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl

theorem exact (n t : ℕ) (s : List Turn) (len : s.length = t)
    (send : (Fin n → Bool) → Sender s) (recv : (Fin n → Bool) → Receiver s)
    (correct : ∀ x y, run s (send x) (recv y) = true ↔ covers (graphFor x y)) :
    n ≤ t ∧ ∃ (s' : List Turn) (a : (Fin n → Bool) → Sender s') (b : (Fin n → Bool) → Receiver s'),
    s'.length = n ∧ ∀ x y, run s' (a x) (b y) = true ↔ covers (graphFor x y) := by
  refine ⟨len ▸ bits_needed send recv correct,oneWay n,sendWord n,
    fun y => receiveWord n (fun x => decide (∃ i, x i = true ∧ y i = true)),by simp [oneWay],?_⟩
  intro x y
  rw [delivers,intersects,decide_eq_true_eq]

end Alexrollo64.MatchingDisjointness
#print axioms Alexrollo64.MatchingDisjointness.exact
