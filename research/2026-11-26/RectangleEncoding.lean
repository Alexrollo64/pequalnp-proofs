import Std

namespace Alexrollo64.RectangleEncoding

/-- For a k by l block, isolate a chosen cell in a square graph of order
k+l−1, with an optional disjoint matching indexed by D as padding. -/
abbrev Rows (R C D : Type) (c : C) := Sum R (Sum {j : C // j ≠ c} D)
abbrev Cols (R C D : Type) (r : R) := Sum C (Sum {i : R // i ≠ r} D)

def graph {R C D : Type} [DecidableEq R] [DecidableEq C] [DecidableEq D]
    (r : R) (c : C) (block : R → C → Bool) : Rows R C D c → Cols R C D r → Bool
  | .inl i,.inl j => block i j
  | .inl i,.inr (.inl s) => decide (i=s.val)
  | .inr (.inl t),.inl j => decide (t.val=j)
  | .inr (.inr d),.inr (.inr e) => decide (d=e)
  | _,_ => false

/-- Match every row to a distinct adjacent column (perfect on finite square graphs). -/
def covers {A B : Type} (g : A → B → Bool) : Prop :=
  ∃ f : A → B, (∀ x y, f x = f y → x = y) ∧ ∀ x, g x (f x) = true

def chooseCol {R C D : Type} [DecidableEq R] (r : R) (c : C) :
    Rows R C D c → Cols R C D r
  | .inl i => if h : i=r then .inl c else .inr (.inl ⟨i,h⟩)
  | .inr (.inl t) => .inl t.val
  | .inr (.inr d) => .inr (.inr d)

def chooseRow {R C D : Type} [DecidableEq C] (r : R) (c : C) :
    Cols R C D r → Rows R C D c
  | .inl j => if h : j=c then .inl r else .inr (.inl ⟨j,h⟩)
  | .inr (.inl s) => .inl s.val
  | .inr (.inr d) => .inr (.inr d)

theorem readCell {R C D : Type} [DecidableEq R] [DecidableEq C] [DecidableEq D]
    (r : R) (c : C) (block : R → C → Bool) :
    covers (graph (D := D) r c block) ↔ block r c = true := by
  constructor
  · rintro ⟨f,inj,edge⟩
    have pivot := edge (.inl r)
    cases h : f (.inl r) with
    | inl j =>
      by_cases eq : j=c
      · simpa [h,graph,eq] using pivot
      let t : {j : C // j ≠ c} := ⟨j,eq⟩
      have must := edge (.inr (.inl t))
      have forced : f (.inr (.inl t)) = .inl j := by
        cases h' : f (.inr (.inl t)) with
        | inl k => have e : j=k := by simpa [h',graph,t] using must
                   simp [e]
        | inr v => cases v <;> simp [h',graph] at must
      have clash := inj _ _ (h.trans forced.symm)
      cases clash
    | inr v =>
      cases v with
      | inl s => have e : r=s.val := by simpa [h,graph] using pivot
                 exact False.elim (s.property e.symm)
      | inr d => simp [h,graph] at pivot
  · intro bit
    have undo (x : Rows R C D c) : chooseRow r c (chooseCol r c x) = x := by
      cases x with
      | inl i => by_cases eq : i=r <;> simp [chooseCol,chooseRow,eq]
      | inr v => cases v with
                 | inl t => simp [chooseCol,chooseRow,t.property]
                 | inr d => rfl
    refine ⟨chooseCol r c,fun x y h => (undo x).symm.trans ((congrArg (chooseRow r c) h).trans (undo y)),?_⟩
    intro x
    cases x with
    | inl i => by_cases eq : i=r <;> simp [chooseCol,graph,eq,bit]
    | inr v => cases v <;> simp [chooseCol,graph]

theorem injective_block {R C D A : Type} [DecidableEq R] [DecidableEq C] [DecidableEq D]
    (encode : (R → C → Bool) → A) (decode : R → C → A → Prop)
    (correct : ∀ r c b, decode r c (encode b) ↔ covers (graph (D := D) r c b))
    (x y : R → C → Bool) (equal : encode x = encode y) : x = y := by
  funext r c
  have eq : (x r c = true) ↔ (y r c = true) := by
    rw [← readCell (D := D),← readCell (D := D),← correct,← correct,equal]
  cases h : x r c <;> cases h' : y r c <;> simp_all

end Alexrollo64.RectangleEncoding
#print axioms Alexrollo64.RectangleEncoding.injective_block
