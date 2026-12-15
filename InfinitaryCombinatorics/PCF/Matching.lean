import InfinitaryCombinatorics.PCF.Diversity

/-! Uniformise the thresholds for the smaller factors. A maximal
family modulo the resulting ideal matches every code on a positive set. -/
namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X Y : Type u} {a : I → Cardinal.{u}} {J : Ideal I}
  {μ σ κ ρ L : Cardinal.{u}} {g : Section a}

theorem uniform_sparse (hu : ℵ₀ < μ) (hi : #I < μ) (hc : SetIdeal.CompleteBelow J σ)
    (hcof : μ.ord.cof < σ ∨ μ.ord.cof = μ) (hs : Sparse J g L)
    (t : I → Cardinal.{u}) (ht : ∀ i, t i < μ) :
    ∃ ρ < μ, Sparse (J.localize (fun i => t i ≤ ρ)) g L := by
  classical
  let p (i : I) : Point μ := Ordinal.ToType.mk ⟨(t i).ord,ord_lt_ord.mpr (ht i)⟩
  let r (x : Point μ) := (Ordinal.ToType.mk.symm x).val.card
  have hr (x) : r x < μ := lt_ord.mp (Ordinal.ToType.mk.symm x).property
  have le (i x) (h : p i ≤ x) : t i ≤ r x := by
    apply ord_le.mp
    simpa only [p,OrderIso.symm_apply_apply] using! Ordinal.ToType.mk.symm.monotone h
  rcases hcof with h | h
  · obtain ⟨S,hS,he⟩ := Order.exists_cof_eq (Point μ)
    have hsize : #S < σ := he.trans_lt ((Ordinal.cof_toType _).trans_lt h)
    have co (i) : ∃ x : S, t i ≤ r x.val := by
      obtain ⟨x,hx,e⟩ := hS (p i)
      exact ⟨⟨x,hx⟩,le i x e⟩
    choose q hq using co
    by_contra! hn
    have bad (x : S) : ∃ d : Point (Order.succ L) → Section a,
        Diverse (J.localize (fun i => t i ≤ r x.val)) g d :=
      not_not.mp (hn _ (hr x.val))
    choose b hb using bad
    apply hs
    refine ⟨fun y i => b (q i) y i,fun y => ?_,fun y z hyz => ?_⟩
    · apply J.subset_small (hc hsize (fun x : S =>
        {i | ¬ b x y i < g i} ∩ {i | t i ≤ r x.val}) (fun x => (hb x).1 y))
      exact fun i e => mem_iUnion.mpr ⟨q i,e,hq i⟩
    · apply J.subset_small (hc hsize (fun x : S =>
        {i | b x y i = b x z i} ∩ {i | t i ≤ r x.val}) (fun x => (hb x).2 y z hyz))
      exact fun i e => mem_iUnion.mpr ⟨q i,e,hq i⟩
  · obtain ⟨x,hx⟩ := strict_bound (κ := μ) ⟨hu.le,h.ge⟩ hi p
    refine ⟨r x,hr x,?_⟩
    have e : (fun i => t i ≤ r x) = (fun _ => True) :=
      funext fun i => propext (iff_true_intro (le i x (hx i).le))
    rw [e,J.localize_true]
    exact hs

theorem Sparse.matching (hs : Sparse J g L) :
    ∃ D : Set (Section a), #D ≤ L ∧ ∀ v, ModLT J v g →
      ∃ d ∈ D, ¬ J.Small (fun i => d i = v i) := by
  classical
  by_contra! h
  let Z := Point (Order.succ L)
  have next (x : Z) (f : ∀ y, y < x → Section a) :
      ∃ v, ModLT J v g ∧ ∀ y hy, J.Small (fun i => f y hy i = v i) := by
    let p := fun y : Iio x => f y.val y.property
    obtain ⟨v,hv,he⟩ := h (range p) (mk_range_le.trans (Order.lt_succ_iff.mp (initial_small x)))
    exact ⟨v,hv,fun y hy => he _ (mem_range_self (⟨y,hy⟩ : Iio x))⟩
  let d : Z → Section a := wellFounded_lt.fix fun x f => (next x f).choose
  have e (x) : d x = (next x (fun y _ => d y)).choose := WellFounded.fix_eq _ _ _
  have lt (x) : ModLT J (d x) g := by
    rw [e x]
    exact (next x (fun y _ => d y)).choose_spec.1
  have ne (x y : Z) (hxy : x < y) : J.Small (fun i => d x i = d y i) := by
    rw [e y]
    exact (next y (fun z _ => d z)).choose_spec.2 x hxy
  apply hs
  refine ⟨d,lt,fun x y hxy => ?_⟩
  rcases hxy.lt_or_gt with h' | h'
  · exact ne x y h'
  · exact J.subset_small (ne y x h') (fun _ he => he.symm)

end InfinitaryCombinatorics.PCF
