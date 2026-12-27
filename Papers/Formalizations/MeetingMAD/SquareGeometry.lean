import Formalizations.MeetingMAD.Boxes

namespace Formalizations.MeetingMAD

open Set

theorem partsSizes_replicate_iff (l k : ℕ) (A : BoxTuple) :
    PartsSizes (List.replicate l k) A ↔ A.length = l ∧ ∀ X ∈ A, X.card = k := by
  induction l generalizing A with
  | zero =>
    cases A <;> simp [PartsSizes]
  | succ l ih =>
    cases A with
    | nil => simp [PartsSizes]
    | cons X A =>
      simp only [List.replicate_succ,PartsSizes,List.length_cons,Nat.succ.injEq,
        List.mem_cons,forall_eq_or_imp,ih]
      constructor
      · rintro ⟨hX,hLen,hAll⟩
        exact ⟨hLen,hX,hAll⟩
      · rintro ⟨hLen,hX,hAll⟩
        exact ⟨hX,hLen,hAll⟩

theorem partsSizes_take {l k : ℕ} {A : BoxTuple}
    (h : PartsSizes (List.replicate l k) A) {d : ℕ} (hd : d ≤ l) :
    PartsSizes (List.replicate d k) (A.take d) := by
  obtain ⟨hlen,hcard⟩ := (partsSizes_replicate_iff l k A).mp h
  apply (partsSizes_replicate_iff _ _ _).mpr
  refine ⟨by simp [List.length_take,hlen,min_eq_left hd],?_⟩
  intro X hX
  exact hcard X (List.mem_of_mem_take hX)

theorem PartsSubset.take {As Bs : BoxTuple} (h : PartsSubset As Bs) (d : ℕ) :
    PartsSubset (As.take d) (Bs.take d) := by
  induction d generalizing As Bs with
  | zero => trivial
  | succ d ih =>
    cases As with
    | nil => cases Bs <;> simp [PartsSubset] at *
    | cons A As =>
      cases Bs with
      | nil => exact False.elim h
      | cons B Bs => exact ⟨h.1,ih h.2⟩

theorem PartsSubset.append {As Bs Cs Ds : BoxTuple} (h : PartsSubset As Bs)
    (h' : PartsSubset Cs Ds) : PartsSubset (As ++ Cs) (Bs ++ Ds) := by
  induction As generalizing Bs with
  | nil =>
    cases Bs with
    | nil => exact h'
    | cons B Bs => exact False.elim h
  | cons A As ih =>
    cases Bs with
    | nil => exact False.elim h
    | cons B Bs => exact ⟨h.1,ih h.2⟩

theorem PartsSubset.refl (As : BoxTuple) : PartsSubset As As := by
  induction As with
  | nil => trivial
  | cons A As ih => exact ⟨Finset.Subset.refl _,ih⟩

/-- A tuple of finite initial parts matches the initial coordinates of
a target tuple. No requirement is imposed on later target coordinates. -/
def PrefixMatch : BoxTuple → BoxTuple → Prop
  | [], _ => True
  | A :: As, B :: Bs => InitialPart A B ∧ PrefixMatch As Bs
  | _, [] => False

theorem PrefixMatch.trans {A B C : BoxTuple} (hAB : PrefixMatch A B)
    (hBC : PrefixMatch B C) : PrefixMatch A C := by
  induction A generalizing B C with
  | nil => trivial
  | cons a A ih =>
    cases B with
    | nil => exact False.elim hAB
    | cons b B =>
      cases C with
      | nil => exact False.elim hBC
      | cons c C => exact ⟨hAB.1.trans hBC.1,ih hAB.2 hBC.2⟩

noncomputable def truncTuple (l k : ℕ) (A : BoxTuple) : BoxTuple :=
  (A.take l).map (fun V => takePart V k)

theorem takePart_subset (V : Finset ℕ) (k : ℕ) : takePart V k ⊆ V := by
  classical
  by_cases h : k ≤ V.card
  · exact (takePart_spec V k h).1.1
  · simp [takePart,h]

theorem truncTuple_subset (l k : ℕ) (A : BoxTuple) :
    PartsSubset (truncTuple l k A) (A.take l) := by
  induction l generalizing A with
  | zero => trivial
  | succ l ih =>
    cases A with
    | nil => trivial
    | cons X A => exact ⟨takePart_subset X k,ih A⟩

theorem truncTuple_size {l k : ℕ} {A : BoxTuple} (hl : l ≤ A.length)
    (h : ∀ X ∈ A.take l, k ≤ X.card) :
    PartsSizes (List.replicate l k) (truncTuple l k A) := by
  apply (partsSizes_replicate_iff _ _ _).mpr
  refine ⟨by simp [truncTuple,List.length_take,min_eq_left hl],?_⟩
  intro X hx
  obtain ⟨Y,hY,rfl⟩ := List.mem_map.mp hx
  exact (takePart_spec Y k (h Y hY)).2

theorem truncTuple_match {l k : ℕ} {A : BoxTuple} (hl : l ≤ A.length)
    (h : ∀ X ∈ A.take l, k ≤ X.card) :
    PrefixMatch (truncTuple l k A) A := by
  induction l generalizing A with
  | zero => trivial
  | succ l ih =>
    cases A with
    | nil => simp at hl
    | cons X A =>
      exact ⟨(takePart_spec X k (h X (by simp))).1,
        ih (by simpa using hl) (fun Y hy => h Y (by simp [hy]))⟩

theorem truncTuple_eq_of_match {A B : BoxTuple} {k : ℕ}
    (h : PrefixMatch A B) (hc : ∀ X ∈ A, X.card = k) :
    truncTuple A.length k B = A := by
  induction A generalizing B with
  | nil => rfl
  | cons X A ih =>
    cases B with
    | nil => exact False.elim h
    | cons Y B =>
      have hcard := hc X (by simp)
      have he : takePart Y k = X := by rw [← hcard]; exact takePart_eq h.1
      simp only [List.length_cons,truncTuple,List.take_succ_cons,List.map_cons,he,List.cons.injEq,true_and]
      exact ih h.2 (fun Z hz => hc Z (by simp [hz]))

theorem truncTuple_eq_of_sizes_match {l k : ℕ} {A B : BoxTuple}
    (hsize : PartsSizes (List.replicate l k) A) (h : PrefixMatch A B) :
    truncTuple l k B = A := by
  obtain ⟨hl,hc⟩ := (partsSizes_replicate_iff _ _ _).mp hsize
  rw [← hl]
  exact truncTuple_eq_of_match h hc

def unionCoords : BoxTuple → BoxTuple → BoxTuple
  | A :: As, B :: Bs => (A ∪ B) :: unionCoords As Bs
  | _, _ => []

def ReservePair (m : ℕ) : BoxTuple → BoxTuple → Prop
  | [], [] => True
  | A :: As, B :: Bs => A.card = m ∧ B.card = m ∧ Separated A B ∧ ReservePair m As Bs
  | _, _ => False

theorem ReservePair.length_eq {m : ℕ} {A B : BoxTuple} (h : ReservePair m A B) :
    A.length = B.length := by
  induction A generalizing B with
  | nil => cases B <;> simp [ReservePair] at *
  | cons X A ih =>
    cases B with
    | nil => exact False.elim h
    | cons Y B => simp [ih h.2.2.2]

theorem ReservePair.usable_size {m : ℕ} {A B : BoxTuple} (h : ReservePair m A B) :
    PartsSizes (List.replicate A.length m) A := by
  induction A generalizing B with
  | nil => trivial
  | cons X A ih =>
    cases B with
    | nil => exact False.elim h
    | cons Y B => exact ⟨h.1,ih h.2.2.2⟩

theorem ReservePair.sub_union {m : ℕ} {A B : BoxTuple} (h : ReservePair m A B) :
    PartsSubset A (unionCoords A B) := by
  induction A generalizing B with
  | nil => cases B <;> simp [unionCoords,PartsSubset]
  | cons X A ih =>
    cases B with
    | nil => exact False.elim h
    | cons Y B => exact ⟨Finset.subset_union_left,ih h.2.2.2⟩

/-- Split every width-2m pool into its actual usable and reserve parts. -/
theorem square_reserve {l m : ℕ} {pools : BoxTuple}
    (hp : PartsSizes (List.replicate l (2*m)) pools) :
    ∃ A B, A.length = l ∧ ReservePair m A B ∧ unionCoords A B = pools := by
  induction l generalizing pools with
  | zero =>
    cases pools with
    | nil => exact ⟨[],[],rfl,trivial,rfl⟩
    | cons X pools => exact False.elim hp
  | succ l ih =>
    cases pools with
    | nil => exact False.elim hp
    | cons X pools =>
      have hp' : X.card = 2*m ∧ PartsSizes (List.replicate l (2*m)) pools := hp
      let A := takePart X m
      let B := X \ A
      have hA := takePart_spec X m (by omega)
      change InitialPart A X ∧ A.card = m at hA
      have hB : B.card = m := by
        have hcard := Finset.card_sdiff_add_card_eq_card hA.1.1
        change (X \ A).card = m
        omega
      have hUnion : A ∪ B = X := by
        ext x
        simp only [B,Finset.mem_union,Finset.mem_sdiff]
        constructor
        · rintro (hx | ⟨hx,_⟩)
          · exact hA.1.1 hx
          · exact hx
        · intro hx
          by_cases h : x ∈ A
          · exact Or.inl h
          · exact Or.inr ⟨hx,h⟩
      obtain ⟨As,Bs,hLen,hres,hU⟩ := ih hp'.2
      exact ⟨A::As,B::Bs,by simp [hLen],⟨hA.2,hB,hA.1.2,hres⟩,
        by simp only [unionCoords,hUnion,hU]⟩

/-- The actual reserve lifting lemma. A desired prefix tuple of arbitrary
length and arity at most m can be extended inside the original complete
m-prefix witness, using later reserve vertices independently per coordinate.
Unspecified coordinates are filled by the usable parts. -/
theorem reserve_extend {m k : ℕ} {A B t : BoxTuple}
    (h : ReservePair m A B) (hk : k ≤ m)
    (ht : ∀ X ∈ t, X.card = k) (hsub : PartsSubset t (A.take t.length)) :
    ∃ u, PartsSizes (List.replicate A.length m) u ∧
      PartsSubset u (unionCoords A B) ∧ PrefixMatch t u := by
  induction t generalizing A B with
  | nil => exact ⟨A,h.usable_size,h.sub_union,trivial⟩
  | cons X t ih =>
    cases A with
    | nil => exact False.elim hsub
    | cons Y A =>
      cases B with
      | nil => exact False.elim h
      | cons Z B =>
        have hX : X.card = k := ht X (by simp)
        have hsep : Separated X Z := fun x hx y hy => h.2.2.1 x (hsub.1 hx) y hy
        obtain ⟨W,hW,hWs,hWc⟩ := extend_initial_part hsep m (by omega)
          (by rw [h.2.1,hX]; omega)
        obtain ⟨u,hu,hUs,hmatch⟩ :=
          ih h.2.2.2 (fun X hx => ht X (by simp [hx])) hsub.2
        exact ⟨W::u,⟨hWc,hu⟩,⟨hWs.trans (Finset.union_subset_union hsub.1 (Finset.Subset.refl _)),hUs⟩,
          ⟨hW,hmatch⟩⟩

end Formalizations.MeetingMAD