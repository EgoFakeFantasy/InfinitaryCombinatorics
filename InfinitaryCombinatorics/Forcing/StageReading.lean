import InfinitaryCombinatorics.Forcing.GoodLimit

/-! Reading names at a bounded stage. Only countably many truth values
are needed even if a ground coordinate has uncountably many alternatives. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

variable {B : Type u} [CompleteBooleanAlgebra B] {J : Type u}
  {S : J → Type u} [∀ j, CompleteBooleanAlgebra (S j)]
  {inc : ∀ j, CompleteLatticeHom (S j) B}

/-- A ccc Boolean algebra has countable subjoins. -/
theorem ChainCondition.reduce (cc : ChainCondition ℵ₁ B) {I : Type u} (f : I → B) :
    ∃ U : Set I, U.Countable ∧ (⨆ i, f i) = ⨆ i ∈ U, f i := by
  let b := ⨆ i, f i
  let t : Option I → B := fun i => Option.elim i bᶜ f
  have total : (⨆ i, t i) = ⊤ := by
    have h : b ≤ ⨆ i, t i := iSup_le (fun i => le_iSup t (some i))
    exact top_unique (sup_compl_eq_top.symm.le.trans (sup_le h (le_iSup t none)))
  obtain ⟨w,l,allw,anti⟩ := refine_cover t total
  let U := {i | w (some i) ≠ ⊥}
  have size : #U < ℵ₁ := cc.indexed (v := fun i : U => w (some i.val))
    (fun i => i.property) (fun i j ne => anti _ _ (fun e => ne (Subtype.ext (Option.some.inj e))))
  refine ⟨U,le_aleph0_iff_set_countable.mp (lt_aleph_one_iff.mp size),
    le_antisymm ?_ (iSup_le fun i => iSup_le fun _ => le_iSup f i)⟩
  calc
    b = b ⊓ (⨆ i, w i) := by rw [allw,inf_top_eq]
    _ ≤ _ := by
      rw [inf_iSup_eq]
      refine iSup_le fun i => ?_
      cases i with
      | none => exact ((inf_le_inf_left b (l none)).trans_eq inf_compl_eq_bot).trans bot_le
      | some i =>
        by_cases h : w (some i) = ⊥
        · exact inf_le_right.trans (h.le.trans bot_le)
        exact inf_le_right.trans (le_iSup_of_le i (le_iSup_of_le h (l (some i))))

def CountablyDirectedStages (inc : ∀ j, CompleteLatticeHom (S j) B) :=
  ∀ U : Set J, U.Countable → ∃ j, ∀ i ∈ U, range (inc i) ⊆ range (inc j)

theorem DenseStages.read (dense : DenseStages inc) (dir : CountablyDirectedStages inc)
    (cc : ChainCondition ℵ₁ B) (b : B) : ∃ j, b ∈ range (inc j) := by
  let f (i : J) := ⨆ a : S i, ⨆ _ : inc i a ≤ b, inc i a
  have all : b = ⨆ i, f i := by
    refine le_antisymm ?_ (iSup_le fun i => iSup_le fun a => iSup_le fun l => l)
    have h : b ⊓ (⨆ i, f i)ᶜ = ⊥ := by
      by_contra n
      obtain ⟨j,a,nz,le⟩ := dense _ n
      have l : inc j a ≤ ⨆ i, f i :=
        le_iSup_of_le j (le_iSup_of_le a (le_iSup_of_le (le.trans inf_le_left) le_rfl))
      exact nz (bot_unique ((le_inf l (le.trans inf_le_right)).trans inf_compl_eq_bot.le))
    exact sup_inf_inf_compl.symm.le.trans (sup_le inf_le_right (h.le.trans bot_le))
  obtain ⟨U,c,eq⟩ := cc.reduce f
  obtain ⟨j,hj⟩ := dir U c
  have mem (i) (hi : i ∈ U) : f i ∈ range (inc j) := by
    apply hj i hi
    exact ⟨⨆ a, ⨆ _ : inc i a ≤ b, a,map_iSup₂ _ _⟩
  choose g hg using mem
  refine ⟨j,⨆ i, ⨆ hi : i ∈ U, g i hi,?_⟩
  rw [map_iSup₂,all.trans eq]
  exact iSup_congr fun i => iSup_congr (hg i)

variable {D : ℕ → Type u}

theorem DenseStages.read_name (dense : DenseStages inc) (dir : CountablyDirectedStages inc)
    (cc : ChainCondition ℵ₁ B) (inj : ∀ j, Function.Injective (inc j))
    {v : ∀ n, D n → B} (hv : PartitionName v) :
    ∃ j, ∃ w : ∀ n, D n → S j, PartitionName w ∧ ∀ n a, inc j (w n a) = v n a := by
  choose idx mem using fun n a => dense.read dir cc (v n a)
  let U (n) := idx n '' {a | v n a ≠ ⊥}
  have count (n) : (U n).Countable := by
    have h : #{a | v n a ≠ ⊥} < ℵ₁ :=
      cc.indexed (v := fun a : {a | v n a ≠ ⊥} => v n a.val) (fun a => a.property)
        (fun a b ne => hv.2 n a.val b.val (fun e => ne (Subtype.ext e)))
    exact (le_aleph0_iff_set_countable.mp (lt_aleph_one_iff.mp h)).image _
  obtain ⟨j,hj⟩ := dir (⋃ n, U n) (countable_iUnion count)
  have lift (n) (a : D n) : ∃ b, inc j b = v n a := by
    by_cases h : v n a = ⊥
    · exact ⟨⊥,(map_bot _).trans h.symm⟩
    exact hj (idx n a) (mem_iUnion_of_mem n (mem_image_of_mem (idx n) h)) (mem n a)
  choose w hw using lift
  refine ⟨j,w,⟨fun n => inj j ?_,fun n a b ne => inj j ?_⟩,hw⟩
  · simp only [map_iSup,hw,map_top,hv.1]
  · rw [map_inf,hw,hw,map_bot,hv.2 n a b ne]

theorem RowsGood.directed_limit {X : Type u} {θ : Cardinal.{u}} {T : ℕ → X → ∀ n, D n → Prop}
    (inj : ∀ j, Function.Injective (inc j)) (dense : DenseStages inc)
    (dir : CountablyDirectedStages inc) (cc : ChainCondition ℵ₁ B)
    (good : ∀ j, RowsGood T θ (S j)) : RowsGood T θ B := by
  intro v hv
  obtain ⟨j,w,hw,eq⟩ := dense.read_name dir cc inj hv
  obtain ⟨H,ne,size,esc⟩ := good j w hw
  refine ⟨H,ne,size,fun x hx => ?_⟩
  simpa only [rowsValue,event,map_iSup,map_iInf,eq,map_bot] using
    congrArg (inc j) (esc x hx)

/-- A nested dense system either reads countable support at one stage
or has a countable nonempty dense subsystem. -/
theorem DenseStages.dichotomy [LinearOrder J] [Nonempty J]
    (dense : DenseStages inc) (mono : Monotone (fun j => range (inc j))) :
    CountablyDirectedStages inc ∨ ∃ U : Set J, U.Countable ∧ Nonempty U ∧
      DenseStages (S := fun i : U => S i.val) (fun i => inc i.val) := by
  by_cases dir : CountablyDirectedStages inc
  · exact Or.inl dir
  unfold CountablyDirectedStages at dir
  push Not at dir
  obtain ⟨U,c,h⟩ := dir
  have cof (j : J) : ∃ i : U, j ≤ i.val := by
    obtain ⟨i,hi,n⟩ := h j
    exact ⟨⟨i,hi⟩,le_of_not_ge (fun l => n (mono l))⟩
  obtain ⟨j⟩ := ‹Nonempty J›
  haveI : Nonempty U := (cof j).nonempty
  let incl (i : U) : CompleteLatticeHom (S i.val) B := inc i.val
  have d : DenseStages (S := fun i : U => S i.val) incl := by
    intro b pos
    obtain ⟨k,a,nz,l⟩ := dense _ pos
    obtain ⟨i,ki⟩ := cof k
    obtain ⟨p,e⟩ := mono ki (mem_range_self a)
    exact ⟨i,p,ne_of_eq_of_ne e nz,e.le.trans l⟩
  exact Or.inr ⟨U,c,inferInstance,d⟩

theorem RowsGood.limit {X : Type u} {θ : Cardinal.{u}} {T : ℕ → X → ∀ n, D n → Prop}
    [LinearOrder J] [Nonempty J] (reg : θ.IsRegular) (unc : ℵ₀ < θ)
    (inj : ∀ j, Function.Injective (inc j)) (dense : DenseStages inc)
    (mono : Monotone (fun j => range (inc j))) (cc : ChainCondition ℵ₁ B)
    (good : ∀ j, RowsGood T θ (S j)) : RowsGood T θ B := by
  rcases dense.dichotomy mono with dir | ⟨U,c,ne,d⟩
  · exact directed_limit inj dense dir cc good
  let incl (i : U) : CompleteLatticeHom (S i.val) B := inc i.val
  exact short_limit (S := fun i : U => S i.val) (inc := incl) reg ((le_aleph0_iff_set_countable.mpr c).trans_lt unc)
    (fun i => inj i.val) d (fun i => good i.val)


end InfinitaryCombinatorics.Forcing
