import InfinitaryCombinatorics.PCF.GammaBounds
import InfinitaryCombinatorics.PCF.GammaRepresentation
import InfinitaryCombinatorics.PCF.GeneratorSystem
import InfinitaryCombinatorics.PCF.Pseudopower

/-!
# Strict Γ-representations

Eisworth, *The Pseudopower Dichotomy*, Definitions 1.4.1–1.4.2. Keep
the size cutoff strict and the maximum of the whole spectrum in the
representation. The conversion from `GammaRep` trims only small sets of
coordinates, first to obtain progressivity and then to a generator.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {a : I → Cardinal.{u}} {J : Ideal I}
  {μ θ σ τ ρ : Cardinal.{u}}

/-- Both comparisons in a representation can be taken pointwise strict
modulo the ideal, including the comparison in cofinality. -/
theorem tcf_iff_strict_sequence (hr : ∀ i, (a i).IsRegular)
    (hj : J.IsProper) (ht : τ.IsRegular) :
    HasTrueCofinality (frame a J) (length τ) ↔
    ∃ d : Point τ → Section a,
      (∀ ⦃x y⦄, x < y → J.Eventually fun i => d x i < d y i) ∧
      ∀ g : Section a, ∃ x, J.Eventually fun i => g i < d x i := by
  constructor
  · intro h
    obtain ⟨s⟩ := strict_scale_of_tcf hr h ht
    refine ⟨s.seq, fun _ _ hxy => J.eventually_mono (s.increasing hxy)
      (fun _ hi => lt_of_not_ge hi.2), fun g => ?_⟩
    obtain ⟨x,hx⟩ := s.cofinal g
    letI := Cardinal.noMaxOrder ht.aleph0_le
    obtain ⟨y,hy⟩ := exists_gt (show Point τ from x)
    exact ⟨y,J.eventually_mono
      ((frame a J).eventuallyLe_eventuallyPointwiseLt_trans hx (s.increasing hy))
      (fun _ hi => lt_of_not_ge hi.2)⟩
  · rintro ⟨d,hd,h⟩
    apply tcf_of_scale a ht
    refine PointwiseStrictScale.toScale (F := frame a J) ⟨d,?_,?_⟩ hj
    · intro x y hxy
      exact J.eventually_mono (hd hxy) fun _ hi => ⟨hi.le,hi.not_ge⟩
    · intro g
      obtain ⟨x,hx⟩ := h g
      exact ⟨x,J.eventually_mono hx fun _ hi => hi.le⟩

theorem possible_of_tcf (hr : ∀ i, (a i).IsRegular) (hj : J.IsProper)
    (ht : τ.IsRegular) (h : HasTrueCofinality (frame a J) (length τ)) :
    Possible a τ := by
  obtain ⟨U,hu,hl⟩ := exists_ultrafilterDual_ideal_extending J hj
  obtain ⟨s⟩ := strict_scale_of_tcf hr h ht
  exact ⟨ht,U,hu,tcf_of_scale a ht ((s.withLargerIdeal U hl).toScale hu.isProper)⟩

/-- Restriction to a subtype gives precisely the spectrum seen by
ultrafilters on the ambient domain concentrating on the support. -/
theorem possible_restrict_iff (hr : ∀ i, (a i).IsRegular) (S : Set I) :
    Possible (fun i : S => a i.val) τ ↔ OnSupport a S τ := by
  constructor
  · rintro ⟨_,U,hu,ht⟩
    have hV := hu.pushforward (Subtype.val : S → I)
    obtain ⟨ρ,hρ,h⟩ := ultra_tcf_indexed hr hV
    obtain ⟨s⟩ := strict_scale_of_tcf hr h hρ
    obtain ⟨t⟩ := strict_restrict hr s S
    have hl : Ideal.Le ((U.pushforward (Subtype.val : S → I)).restrictAlong
        (Subtype.val : S → I)) U := fun _ h' =>
      U.subset_small h' fun i hi => ⟨i,rfl,hi⟩
    obtain rfl := unique_tcf _ (tcf_of_scale _ hρ ((t.withLargerIdeal U hl).toScale hu.isProper)) ht
    exact ⟨_,hV,fun hn => hu.isProper (U.subset_small hn fun i _ => i.property),h⟩
  · rintro ⟨U,hu,hn,ht⟩
    have he := (hu.small_or_compl_small (· ∈ S)).resolve_left hn
    have hv := hu.restrictAlong (Subtype.val : S → I) Subtype.val_injective
      (U.eventually_mono he fun i hi => ⟨⟨i,hi⟩,rfl⟩)
    obtain ⟨ρ,hρ,h⟩ := ultra_tcf_indexed hr hu
    obtain rfl := unique_tcf a h ht
    obtain ⟨s⟩ := strict_scale_of_tcf hr h hρ
    obtain ⟨t⟩ := strict_restrict hr s S
    exact ⟨hρ,_,hv,tcf_of_scale _ hρ (t.toScale hv.isProper)⟩

/-- When a product has true cofinality τ, its ideal already concentrates
on *every* generator at τ. -/
theorem Generates.eventually_of_tcf {S : Set I} (hg : Generates a τ S)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (ht : τ.IsRegular) (h : HasTrueCofinality (frame a J) (length τ)) :
    J.Eventually (· ∈ S) := by
  by_contra hn
  obtain ⟨U,hu,hl,he⟩ := (SetIdeal.positive_iff_ultra J Sᶜ).mp hn
  obtain ⟨s⟩ := strict_scale_of_tcf hr h ht
  have hU := tcf_of_scale a ht ((s.withLargerIdeal U hl).toScale hu.isProper)
  exact ultra_generator hr hp hg hu hU (U.subset_small he fun _ hi hn' => hn' hi)

theorem Generates.possible_le {S : Set I} (hg : Generates a τ S)
    (hr : ∀ i, (a i).IsRegular) (h : Possible (fun i : S => a i.val) ρ) : ρ ≤ τ := by
  obtain ⟨U,hu,hn,ht⟩ := (possible_restrict_iff hr S).mp h
  exact Order.lt_succ_iff.mp ((cofBelow_iff a ht _).mp (hg.small U hu hn))

/-- A representation with the strict cutoff of Eisworth's Definitions
1.4.1–1.4.2. Labels enumerate a set of distinct regular cardinals. The
tail condition expresses both unboundedness and inclusion of the
bounded ideal, since J is proper. The usual parameter conventions
σ ≤ cf μ < θ ≤ μ and regularity of σ, θ need not be imposed for the
comparison lemmas below. -/
def GammaRepresentable (μ θ σ τ : Cardinal.{u}) : Prop :=
  μ.IsSingular ∧ μ < τ ∧ τ.IsRegular ∧
    ∃ (I : Type u) (a : I → Cardinal.{u}) (J : Ideal I),
      #I < θ ∧ Function.Injective a ∧ (∀ i, (a i).IsRegular) ∧
      (∀ i, #I < a i) ∧ (∀ i, a i < μ) ∧ J.IsProper ∧ SetIdeal.CompleteBelow J σ ∧
      (∀ ρ < μ, J.Eventually (fun i => ρ < a i)) ∧
      HasTrueCofinality (frame a J) (length τ) ∧ IsGreatest {ν | Possible a ν} τ

noncomputable def ppGammaStrict (μ θ σ : Cardinal.{u}) : Cardinal.{u} :=
  sSup {τ | GammaRepresentable μ θ σ τ}

/-- Restriction to a large set preserves both properness and the same true cofinality. -/
theorem restrict_tcf (hr : ∀ i, (a i).IsRegular) (hj : J.IsProper)
    (ht : τ.IsRegular) (h : HasTrueCofinality (frame a J) (length τ))
    {S : Set I} (he : J.Eventually (· ∈ S)) :
    (J.restrictAlong (Subtype.val : S → I)).IsProper ∧
    HasTrueCofinality (frame (fun i : S => a i.val)
      (J.restrictAlong (Subtype.val : S → I))) (length τ) := by
  have hp : (J.restrictAlong (Subtype.val : S → I)).IsProper := by
    intro hn
    apply hj
    exact J.subset_small (J.union_small hn he) fun i _ =>
      or_iff_not_imp_right.mpr fun hi => ⟨⟨i,not_not.mp hi⟩,rfl,trivial⟩
  obtain ⟨s⟩ := strict_scale_of_tcf hr h ht
  obtain ⟨t⟩ := strict_restrict hr s S
  exact ⟨hp,tcf_of_scale _ ht (t.toScale hp)⟩

private theorem restrict_tails (h : ∀ ρ < μ, J.Eventually fun i => ρ < a i) (S : Set I) :
    ∀ ρ < μ, (J.restrictAlong (Subtype.val : S → I)).Eventually fun i => ρ < a i.val := by
  intro ρ hρ
  apply J.subset_small (h ρ hρ)
  rintro _ ⟨i,rfl,hi⟩
  exact hi

/-- Shrink a progressive representation to a full-measure set on which
τ is maximal in the spectrum. The ideal is restricted, not completed or
replaced by an ultrafilter. -/
theorem exists_maximal_support (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hj : J.IsProper) (ht : τ.IsRegular) (h : HasTrueCofinality (frame a J) (length τ)) :
    ∃ S : Set I, J.Eventually (· ∈ S) ∧ Generates a τ S ∧
      IsGreatest {ν | Possible (fun i : S => a i.val) ν} τ := by
  obtain ⟨S,hS⟩ := progressive_generator hr hp (possible_of_tcf hr hj ht h)
  have he := hS.eventually_of_tcf hr hp ht h
  obtain ⟨hK,hT⟩ := restrict_tcf hr hj ht h he
  exact ⟨S,he,hS,possible_of_tcf (fun _ => hr _) hK ht hT,fun _ hs => hS.possible_le hr hs⟩

theorem GammaRep.representable (h : GammaRep μ ρ σ τ) (hm : μ.IsSingular)
    (hρ : ρ < θ) (hμ : ρ < μ) : GammaRepresentable μ θ σ τ := by
  obtain ⟨ht,I,a,J,hi,hin,hr,hb,hj,hc,he,h⟩ := h
  let T := {i | #I < a i}
  have hT : J.Eventually (· ∈ T) := he _ (hi.trans_lt hμ)
  let b (i : T) := a i.val
  have hr' : ∀ i, (b i).IsRegular := fun i => hr i.val
  have hp : ∀ i, #T < b i := fun i => (mk_subtype_le _).trans_lt i.property
  obtain ⟨htj,htt⟩ := restrict_tcf hr hj ht h hT
  obtain ⟨S,hS,_,hmax⟩ := exists_maximal_support hr' hp htj ht htt
  obtain ⟨hsj,hst⟩ := restrict_tcf hr' htj ht htt hS
  have he' := restrict_tails (a := b) (restrict_tails he T) S
  have hlt : μ < τ := by
    apply lt_of_not_ge
    intro hle
    rcases hle.eq_or_lt with rfl | hle
    · exact hm.not_isRegular ht
    · exact hsj.not_eventually_of_forall_not
        (fun i => (hmax.2 (possible_coordinate _ (fun j : S => hr' j.val) i)).not_gt)
        (he' τ hle)
  exact ⟨hm,hlt,ht,S,fun i => b i.val,_,(mk_subtype_le _).trans_lt
    ((mk_subtype_le _).trans_lt (hi.trans_lt hρ)),
    (hin.comp Subtype.val_injective).comp Subtype.val_injective,
    fun i => hr' i.val,fun i => (mk_subtype_le _).trans_lt (hp i.val),fun i => hb _,
    hsj,complete_restrict (complete_restrict hc T) S,he',hst,hmax⟩

theorem GammaRepresentable.to_gammaRep (h : GammaRepresentable μ θ σ τ) :
    ∃ ρ < θ, GammaRep μ ρ σ τ := by
  obtain ⟨_,_,ht,I,a,J,hi,hin,hr,_,hb,hj,hc,he,h,_⟩ := h
  exact ⟨#I,hi,ht,I,a,J,le_rfl,hin,hr,hb,hj,hc,he,h⟩

theorem gammaRepresentable_iff (hm : μ.IsSingular) (hθ : θ ≤ μ) :
    GammaRepresentable μ θ σ τ ↔ ∃ ρ < θ, GammaRep μ ρ σ τ := by
  refine ⟨GammaRepresentable.to_gammaRep,?_⟩
  rintro ⟨ρ,hρ,h⟩
  exact h.representable hm hρ (hρ.trans_le hθ)

theorem gammaRepresentable_succ_iff (hm : μ.IsSingular) (hρ : ρ < μ) :
    GammaRepresentable μ (Order.succ ρ) σ τ ↔ GammaRep μ ρ σ τ := by
  refine ⟨fun h => ?_,fun h => h.representable hm (Order.lt_succ _) hρ⟩
  obtain ⟨_,_,ht,I,a,J,hi,hin,hr,_,hb,hj,hc,he,h,_⟩ := h
  exact ⟨ht,I,a,J,Order.lt_succ_iff.mp hi,hin,hr,hb,hj,hc,he,h⟩

theorem GammaRepresentable.cof_bounds (h : GammaRepresentable μ θ σ τ) :
    σ ≤ μ.ord.cof ∧ μ.ord.cof < θ := by
  obtain ⟨_,hρ,h⟩ := h.to_gammaRep
  exact ⟨h.cof_bounds.1,h.cof_bounds.2.trans_lt hρ⟩

/-- Monotonicity in size and reverse monotonicity in completeness,
Eisworth (1.4.8). -/
theorem GammaRepresentable.mono {θ' σ' : Cardinal.{u}}
    (h : GammaRepresentable μ θ σ τ) (hθ : θ ≤ θ') (hσ : σ' ≤ σ) :
    GammaRepresentable μ θ' σ' τ := by
  obtain ⟨hm,hl,ht,I,a,J,hi,hin,hr,hp,hb,hj,hc,he,h,ha⟩ := h
  exact ⟨hm,hl,ht,I,a,J,hi.trans_le hθ,hin,hr,hp,hb,hj,
    fun _ hx => hc (hx.trans_le hσ),he,h,ha⟩

theorem GammaRepresentable.upper (h : GammaRepresentable μ θ σ τ) : τ ≤ μ ^ θ := by
  have hn := (aleph0_pos.trans_le h.1.aleph0_le).ne'
  obtain ⟨_,hρ,h⟩ := h.to_gammaRep
  exact (h.upper hn).trans (power_le_power_left hn hρ.le)

theorem GammaRepresentable.le_pp (h : GammaRepresentable μ θ σ τ) :
    τ ≤ ppGammaStrict μ θ σ :=
  le_csSup (s := {ν | GammaRepresentable μ θ σ ν})
    ⟨μ ^ θ,fun _ hx => GammaRepresentable.upper hx⟩ h

theorem ppGammaStrict_mono {θ' σ' : Cardinal.{u}} (μ : Cardinal.{u})
    (hθ : θ ≤ θ') (hσ : σ' ≤ σ) :
    ppGammaStrict μ θ σ ≤ ppGammaStrict μ θ' σ' :=
  csSup_le' fun _ hx => (GammaRepresentable.mono hx hθ hσ).le_pp

theorem ppGammaStrict_succ (hm : μ.IsSingular) (hρ : ρ < μ) :
    ppGammaStrict μ (Order.succ ρ) σ = ppGamma μ ρ σ := by
  simp only [ppGammaStrict,ppGamma,gammaRepresentable_succ_iff hm hρ]

/-- At a limit size parameter one takes the supremum over smaller
inclusive cutoffs, not the inclusive cutoff at θ itself. -/
theorem ppGammaStrict_eq_sSup (hm : μ.IsSingular) (hθ : θ ≤ μ) :
    ppGammaStrict μ θ σ = sSup {ν | ∃ ρ < θ, ν = ppGamma μ ρ σ} := by
  have hi (ρ) (hρ : ρ < θ) : ppGamma μ ρ σ ≤ ppGammaStrict μ θ σ := by
    rw [← ppGammaStrict_succ hm (hρ.trans_le hθ)]
    exact ppGammaStrict_mono μ (Order.succ_le_iff.mpr hρ) le_rfl
  have hu : ppGammaStrict μ θ σ ∈ upperBounds {ν | ∃ ρ < θ, ν = ppGamma μ ρ σ} := by
    rintro _ ⟨ρ,hρ,rfl⟩
    exact hi ρ hρ
  refine le_antisymm (csSup_le' ?_) (csSup_le' hu)
  intro τ ht
  obtain ⟨ρ,hρ,h⟩ := GammaRepresentable.to_gammaRep ht
  exact (h.le_pp (aleph0_pos.trans_le hm.aleph0_le).ne').trans
    (le_csSup ⟨_,hu⟩ ⟨ρ,hρ,rfl⟩)

/-- Shrinking to one coordinate per cardinal preserves true cofinality.
The old and new domains may differ. Bounds on the fibres are essential:
a projection need not transport an increasing sequence term by term. -/
theorem tcf_pushforward_of_small_fibres {B : Type u} {b : B → Cardinal.{u}}
    (p : I → B) (eq : ∀ i, a i = b (p i)) (hr : ∀ j, (b j).IsRegular)
    (hl : ∀ j, #{i // p i = j} < b j) (hj : J.IsProper) (ht : τ.IsRegular)
    (h : HasTrueCofinality (frame a J) (length τ)) :
    HasTrueCofinality (frame b (J.pushforward p)) (length τ) := by
  classical
  obtain rfl : a = fun i => b (p i) := funext eq
  obtain ⟨d,hd,co⟩ := (tcf_iff_strict_sequence (fun i => hr (p i)) hj ht).mp h
  have bound (x : Point τ) (j : B) :
      ∃ z : Point (b j), ∀ i (e : p i = j), (e ▸ d x i) < z := by
    let f : {i // p i = j} → Point (b j) := fun i => i.property ▸ d x i.val
    obtain ⟨z,hz⟩ := strict_bound (hr j) (hl j) f
    exact ⟨z,fun i e => hz ⟨i,e⟩⟩
  choose g hg using bound
  have step (x : Point τ) (i) : d x i < g x (p i) := hg x _ i rfl
  have dir : (frame b (J.pushforward p)).PointwiseStrictDirectedBelow τ := by
    intro T hT f
    change T → Section b at f
    choose y hy using fun t => co (fun i => f t (p i))
    obtain ⟨z,hz⟩ := strict_bound ht hT y
    refine ⟨g z,fun t => ?_⟩
    exact J.eventually_mono (J.eventually_and (hy t) (hd (hz t))) fun i hi =>
      let l := (hi.1.trans hi.2).trans (step z i)
      ⟨l.le,l.not_ge⟩
  obtain ⟨s⟩ := pointwiseStrictDominatingSequence_of_directedBelow ht dir g
  apply tcf_of_scale b ht
  refine PointwiseStrictScale.toScale (F := frame b (J.pushforward p))
    ⟨s.seq,s.increasing,?_⟩ (hj.pushforward p)
  intro f
  obtain ⟨x,hx⟩ := co (fun i => f (p i))
  refine ⟨x,?_⟩
  exact J.eventually_mono (J.eventually_and hx (s.dominates x)) fun i hi =>
    (hi.1.trans (step x i)).le.trans hi.2.1

theorem GammaRepresentable.represented (h : GammaRepresentable μ (Order.succ ρ) σ τ) :
    Represented μ ρ τ := by
  obtain ⟨_,_,ht,I,a,J,hi,_,hr,hp,hb,hj,_,he,h,_⟩ := h
  let f (i : I) : Point μ := Ordinal.ToType.mk ⟨(a i).ord,ord_lt_ord.mpr (hb i)⟩
  let S := range f
  let p (i : I) : S := ⟨f i,mem_range_self _⟩
  let b (x : S) := (Ordinal.ToType.mk.symm x.val).val.card
  have eq (x : S) : (b x).ord = (Ordinal.ToType.mk.symm x.val).val ∧ ∃ i, b x = a i := by
    obtain ⟨_,i,rfl⟩ := x
    simp only [b,f,OrderIso.symm_apply_apply,card_ord]
    exact ⟨trivial,i,rfl⟩
  have hmono : StrictMono b := fun x y hxy => ord_lt_ord.mp (by
    rw [(eq x).1,(eq y).1]
    exact Ordinal.ToType.mk.symm.strictMono (show x.val < y.val from hxy))
  have ha (i) : a i = b (p i) := by simp [b,p,f]
  have hreg (x) : (b x).IsRegular := by obtain ⟨i,e⟩ := (eq x).2; exact e.symm ▸ hr i
  have hlt (x) : b x < μ := by obtain ⟨i,e⟩ := (eq x).2; exact e.trans_lt (hb i)
  have hprog (x) : #I < b x := by obtain ⟨i,e⟩ := (eq x).2; exact (hp i).trans_eq e.symm
  have he' (ν) (hν : ν < μ) : (J.pushforward p).Eventually (fun i => ν < b i) :=
    J.eventually_mono (he ν hν) fun i hi => hi.trans_eq (ha i)
  refine ⟨ht,S,b,J.pushforward p,mk_range_le.trans (Order.lt_succ_iff.mp hi),hmono,
    ⟨hreg,hlt,?_⟩,fun i => mk_range_le.trans_lt (hprog i),hj.pushforward p,
    fun i => (J.pushforward p).eventually_mono (he' _ (hlt i)) fun j h => (hmono.lt_iff_lt.mp h).le,
    tcf_pushforward_of_small_fibres p ha hreg
      (fun j => (mk_subtype_le _).trans_lt (hprog j)) hj ht h⟩
  intro ν hν
  by_contra! hn
  apply (hj.pushforward p).not_eventually_of_forall_not _ (he' _ hν)
  intro i hi
  obtain ⟨j,hj',h⟩ := hn i
  exact hi.not_ge ((hmono.monotone hj').trans h)

theorem complete_aleph0 (J : Ideal I) : SetIdeal.CompleteBelow J ℵ₀ := by
  intro X hx f hf
  haveI : Finite X := mk_lt_aleph0_iff.mp hx
  letI := Fintype.ofFinite X
  apply J.subset_small ((J.finset_small_iff Finset.univ (fun x i => i ∈ f x)).mpr
    (fun x _ => hf x))
  intro i hi
  obtain ⟨x,hx⟩ := mem_iUnion.mp hi
  exact ⟨x,Finset.mem_univ x,hx⟩

theorem Represented.gammaRep (h : Represented μ ρ τ) : GammaRep μ ρ ℵ₀ τ := by
  obtain ⟨ht,S,a,J,hi,ha,hf,_,hj,he,h⟩ := h
  refine ⟨ht,S,a,J,hi,ha.injective,hf.regular,hf.below,hj,complete_aleph0 J,?_,h⟩
  intro ν hν
  obtain ⟨i,h⟩ := hf.tend ν hν
  exact J.eventually_mono (he i) h

/-- The ordinary indexed pseudopower is the finite-completeness
specialization, with the successor of the *inclusive* size bound. -/
theorem gammaRepresentable_aleph0_iff (hm : μ.IsSingular) (hρ : ρ < μ) :
    GammaRepresentable μ (Order.succ ρ) ℵ₀ τ ↔ Represented μ ρ τ :=
  ⟨GammaRepresentable.represented,
    fun h => (gammaRepresentable_succ_iff hm hρ).mpr h.gammaRep⟩

theorem ppGammaStrict_aleph0 (hm : μ.IsSingular) (hρ : ρ < μ) :
    ppGammaStrict μ (Order.succ ρ) ℵ₀ = ppAt μ ρ := by
  simp only [ppGammaStrict,ppAt,gammaRepresentable_aleph0_iff hm hρ]

theorem ppGammaStrict_cof (hm : μ.IsSingular) :
    ppGammaStrict μ (Order.succ μ.ord.cof) ℵ₀ = pseudopower μ :=
  ppGammaStrict_aleph0 hm hm.cof_ord_lt

end InfinitaryCombinatorics.PCF
