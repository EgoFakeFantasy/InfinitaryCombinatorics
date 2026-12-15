import InfinitaryCombinatorics.PCF.GammaProduct
import InfinitaryCombinatorics.PCF.Profile

/-! Γ(θ⁺,σ)-representability. The bound θ on the size of the set of
regulars is inclusive. Injectivity enforces the set interpretation. -/
namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {a : I → Cardinal.{u}} {J : Ideal I}
  {κ θ σ ν τ L : Cardinal.{u}}

def GammaRep (ν θ σ τ : Cardinal.{u}) : Prop :=
  τ.IsRegular ∧ ∃ (I : Type u) (a : I → Cardinal.{u}) (J : Ideal I),
    #I ≤ θ ∧ Function.Injective a ∧ (∀ i, (a i).IsRegular) ∧ (∀ i, a i < ν) ∧
    J.IsProper ∧ SetIdeal.CompleteBelow J σ ∧
    (∀ ρ < ν, J.Eventually (fun i => ρ < a i)) ∧
    HasTrueCofinality (frame a J) (length τ)

noncomputable def ppGamma (ν θ σ : Cardinal.{u}) : Cardinal.{u} :=
  sSup {τ | GammaRep ν θ σ τ}

theorem GammaRep.upper (h : GammaRep ν θ σ τ) (hn : ν ≠ 0) : τ ≤ ν ^ θ := by
  obtain ⟨_,I,a,J,hi,_,_,ha,_,_,_,ht⟩ := h
  have hu := ht.cardinal_le_of_cofinalFamily (fun x : Section a => x)
    (fun g => ⟨g, (frame a J).eventuallyLe_refl g⟩)
  calc
    τ ≤ #(Section a) := (mk_length_level τ).symm.trans_le hu
    _ = Cardinal.prod (fun i => #(Point (a i))) := mk_pi _
    _ ≤ Cardinal.prod (fun _ : I => ν) := Cardinal.prod_le_prod _ _ fun i =>
      (mk_ord_toType _).trans_le (ha i).le
    _ = ν ^ #I := prod_const' _ _
    _ ≤ ν ^ θ := power_le_power_left hn hi

theorem GammaRep.le_pp (h : GammaRep ν θ σ τ) (hn : ν ≠ 0) : τ ≤ ppGamma ν θ σ :=
  le_csSup (s := {μ | GammaRep ν θ σ μ}) ⟨ν ^ θ,fun _ hx => GammaRep.upper hx hn⟩ h

theorem complete_restrict (hc : SetIdeal.CompleteBelow J σ) (T : Set I) :
    SetIdeal.CompleteBelow (J.restrictAlong (Subtype.val : T → I)) σ := by
  intro X hx f hf
  apply J.subset_small (hc hx (fun x => {i | ∃ t : T, t.val = i ∧ t ∈ f x}) hf)
  rintro _ ⟨i,rfl,hi⟩
  obtain ⟨x,hx⟩ := mem_iUnion.mp hi
  exact mem_iUnion.mpr ⟨x,i,rfl,hx⟩

theorem strict_restrict (hr : ∀ i, (a i).IsRegular)
    (s : PointwiseStrictScale (frame a J) (length τ)) (T : Set I) :
    Nonempty (PointwiseStrictScale
      (frame (fun i : T => a i.val) (J.restrictAlong (Subtype.val : T → I))) (length τ)) := by
  classical
  refine ⟨⟨fun x i => s.seq x i.val, ?_, ?_⟩⟩
  · intro x y h
    apply J.subset_small (s.increasing h)
    rintro _ ⟨i,rfl,hi⟩
    exact hi
  · intro g
    let f : Section a := fun i =>
      if hi : i ∈ T then g ⟨i,hi⟩ else Ordinal.ToType.mk ⟨0,(hr i).ord_pos⟩
    obtain ⟨x,hx⟩ := s.cofinal f
    refine ⟨x,J.subset_small hx ?_⟩
    rintro _ ⟨i,rfl,hi⟩
    have he : f i.val = g i := dif_pos i.property
    change ¬ (frame a J).le i.val (f i.val) _
    rw [he]
    exact hi

theorem GammaRep.cof_bounds (h : GammaRep ν θ σ τ) :
    σ ≤ ν.ord.cof ∧ ν.ord.cof ≤ θ := by
  obtain ⟨_,I,a,J,hi,_,_,ha,hj,hc,ht,_⟩ := h
  let p (i : I) : Point ν := Ordinal.ToType.mk ⟨(a i).ord,ord_lt_ord.mpr (ha i)⟩
  have he : ν.ord.cof = Order.cof (Point ν) := (Ordinal.cof_toType _).symm
  have small (x : Point ν) : J.Small (fun i => p i ≤ x) := by
    let o := (Ordinal.ToType.mk.symm x).val
    apply J.subset_small (ht o.card (lt_ord.mp (Ordinal.ToType.mk.symm x).property))
    intro i h
    have hle : (a i).ord ≤ o := by
      have hw := Ordinal.ToType.mk.symm.monotone (show p i ≤ x from h)
      simpa only [p,OrderIso.symm_apply_apply] using! hw
    exact (ord_le.mp hle).not_gt
  rw [he]
  constructor
  · obtain ⟨S,hs,he⟩ := Order.exists_cof_eq (Point ν)
    by_contra! hl
    apply hj
    apply J.subset_small (hc (he.trans_lt hl) (fun x : S => {i | p i ≤ x.val})
      (fun x => small x.val))
    intro i _
    obtain ⟨x,hx,h⟩ := hs (p i)
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,h⟩
  · have co : IsCofinal (range p) := by
      intro x
      by_contra! h
      exact hj (J.subset_small (small x) fun i _ => (h (p i) (mem_range_self i)).le)
    exact (Order.cof_le co).trans (mk_range_le.trans hi)

/-- Above the ambient size, no coordinate can be positive. Cut at the
least cardinal with a positive initial segment and remove its last fibre. -/
theorem extract_gamma_support (hr : ∀ i, (a i).IsRegular) (hin : Function.Injective a)
    (hmin : ∀ i, κ < a i) (hle : ∀ i, a i ≤ L) (hj : J.IsProper)
    {S : Set I} (he : J.Eventually (· ∈ S))
    (ht : L < τ) (hτ : τ.IsRegular) (s : PointwiseStrictScale (frame a J) (length τ)) :
    ∃ ν, κ < ν ∧ ν ≤ L ∧ ∃ T : Set I, T ⊆ S ∧ ¬ J.Small (· ∈ T) ∧
      (∀ i ∈ T, a i < ν) ∧ (∀ ρ < ν, J.Small (fun i => a i ≤ ρ)) := by
  classical
  have fiber (ρ) : J.Small (fun i => a i = ρ) := by
    by_contra hn
    obtain ⟨U,hu,hl,hU⟩ := (SetIdeal.positive_iff_ultra J {i | a i = ρ}).mp hn
    have pos : ¬ U.Small (fun i => a i = ρ) :=
      fun h => hu.not_small_and_compl_small _ ⟨h,hU⟩
    have ex : ∃ i, a i = ρ := by
      by_contra! h
      exact pos (U.subset_small U.empty_small fun i hi => h i hi)
    obtain ⟨i, rfl⟩ := ex
    have hsing : U.Eventually (fun j => j = i) :=
      U.subset_small hU fun _ h heq => h (hin heq)
    have eq : U = Ideal.excludePoint i :=
      (hu.pushforward_eq_excludePoint_iff_eventually_eq id i).mpr hsing
    have hu' := tcf_of_scale a hτ ((s.withLargerIdeal U hl).toScale hu.isProper)
    rw [eq] at hu'
    exact ht.not_ge ((unique_tcf a hu' (principal_tcf a hr i)).trans_le (hle i))
  let P := {ρ : Cardinal.{u} | ¬ J.Small (fun i => a i ≤ ρ)}
  have hL : L ∈ P := fun h => hj (J.subset_small h fun i _ => hle i)
  obtain ⟨ν,hn,hm⟩ := Cardinal.lt_wf.has_min P ⟨L,hL⟩
  let T := {i | i ∈ S ∧ a i < ν}
  have hpos : ¬ J.Small (· ∈ T) := by
    intro h
    apply hn
    apply J.subset_small (J.union_small (J.union_small h he) (fiber ν))
    intro i hi
    rcases (show a i ≤ ν from hi).eq_or_lt with h'|h'
    · exact Or.inr h'
    exact Or.inl (or_iff_not_imp_right.mpr fun hx => ⟨not_not.mp hx,h'⟩)
  have hk : κ < ν := by
    by_contra! h
    exact hpos (J.subset_small J.empty_small fun i hi => (hmin i).not_ge (hi.2.le.trans h))
  exact ⟨ν,hk,le_of_not_gt (hm L hL),T,fun _ hi => hi.1,hpos,
    fun _ hi => hi.2,fun ρ hρ => by_contra fun h => hm ρ h hρ⟩

/-- The original representation consequence after forgetting the
specific support and the original ideal. -/
theorem extract_gamma (hr : ∀ i, (a i).IsRegular) (hin : Function.Injective a)
    (hmin : ∀ i, κ < a i) (hle : ∀ i, a i ≤ L) (hj : J.IsProper)
    (hc : SetIdeal.CompleteBelow J σ) {S : Set I} (hs : #S ≤ θ) (he : J.Eventually (· ∈ S))
    (ht : L < τ) (hτ : τ.IsRegular) (s : PointwiseStrictScale (frame a J) (length τ)) :
    ∃ ν, κ < ν ∧ ν ≤ L ∧ GammaRep ν θ σ τ := by
  obtain ⟨ν,hk,hv,T,hT,hpos,ha,he'⟩ := extract_gamma_support hr hin hmin hle hj he ht hτ s
  let K := J.restrictAlong (Subtype.val : T → I)
  have hK : K.IsProper := fun h => hpos (J.subset_small h fun i hi => ⟨⟨i,hi⟩,rfl,trivial⟩)
  obtain ⟨t⟩ := strict_restrict hr s T
  refine ⟨ν,hk,hv,hτ,T,fun i => a i.val,K,
    (mk_le_mk_of_subset hT).trans hs,
    hin.comp Subtype.val_injective,fun i => hr _,fun i => ha i.val i.property,hK,
    complete_restrict hc T,?_,tcf_of_scale _ hτ (t.toScale hK)⟩
  intro ρ hρ
  apply J.subset_small (he' ρ hρ)
  rintro _ ⟨i,rfl,h⟩
  exact le_of_not_gt h

end InfinitaryCombinatorics.PCF
