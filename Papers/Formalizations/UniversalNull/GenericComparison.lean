import Formalizations.UniversalNull.WitnessReduction
import Formalizations.UniversalNull.SmallTrace

/-! # Identify the name quotient with the evaluated extension -/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
universe u

/-! The internal quotient and the well-founded valuation use the
same ground names and the same generic. This membership isomorphism
lets us reuse the library's exact domination predicate at its declared
universe level, without changing any model-theoretic quantifier. -/
section
open InfinitaryCombinatorics.Forcing
open InfinitaryCombinatorics.Forcing.Boolean (Name Assignment)
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.SmallGraph YesMetaZFC.Model.Forcing.Internal
attribute [local implicit_reducible] sg_model FirstOrderSemantics.reduct

open scoped InfinitaryCombinatorics.Forcing
open InfinitaryCombinatorics.CountableSupport

open YesMetaZFC.Model.Forcing
variable {B : Type u} [CompleteBooleanAlgebra B] (G : ReflectedGround B)
    (U : G.M.Domain → Prop)

abbrev ReflectedGround.quotientWorld :=
  extension_l G.M (ZFC.models_zf_l G.zfc) G.D G.R G.z U

variable {U}

theorem ReflectedGround.name_evaluation (g : Generic_d G.M G.D G.R G.z U) :
    ∃ e : (G.quotientWorld U).Domain ≃ (G.extension U).Domain,
      (∀ x y, (G.quotientWorld U).mem x y ↔ (G.extension U).mem (e x) (e y)) ∧
      ∀ x t, Qval_d G.M G.D G.R G.z U t x → Val_d G.M G.D U t (e x).val := by
  let Z := ZFC.models_zf_l G.zfc
  choose a n h using fun x : (G.quotientWorld U).Domain => value_name_l x
  choose v hv _ using fun x =>
    val_exists_unique_l G.M G.wellFounded (ground_setlike_l G.M) G.D U (n x)
  let f (x : (G.quotientWorld U).Domain) : (G.extension U).Domain :=
    ⟨v x,(G.val_range U _).mpr ⟨a x,hv x⟩⟩
  have read (x) (t) (k : Qval_d G.M G.D G.R G.z U t x) : Val_d G.M G.D U t (f x).val := by
    obtain ⟨y,m,_⟩ := val_exists_unique_l G.M G.wellFounded (ground_setlike_l G.M) G.D U
      (qval_name_l k)
    have b := (qval_eq_l G.conditions Z g k (h x)).mpr rfl
    have l := (val_eq_forcing_l G.conditions (ZF.modelsKP Z) (ZF.separates_l Z) g m (hv x)).mp b
    change Val_d G.M G.D U t (v x)
    exact l ▸ m
  have inj : Function.Injective f := by
    intro x y hxy
    apply (qval_eq_l G.conditions Z g (h x) (h y)).mp
    exact (val_eq_forcing_l G.conditions (ZF.modelsKP Z) (ZF.separates_l Z) g
      (hv x) (hv y)).mpr (congrArg Subtype.val hxy)
  have onto : Function.Surjective f := by
    intro y
    obtain ⟨t,k⟩ := (G.val_range U _).mp y.property
    have nam : Name_d G.M G.D t := by
      obtain ⟨_,d,_⟩ := k
      exact d.1
    obtain ⟨x,s⟩ := name_value_l (R := G.R) (z := G.z) (U := U) nam
    exact ⟨x,Subtype.ext (val_unique_l (read x _ s) k)⟩
  refine ⟨Equiv.ofBijective f ⟨inj,onto⟩,fun x y => ?_,read⟩
  exact (qval_mem_forcing_l G.conditions Z g (h x) (h y)).symm.trans
    (val_mem_forcing_l G.conditions (ZF.modelsKP Z) (ZF.separates_l Z) g (hv x) (hv y))

theorem ReflectedGround.quotient_wf (g : Generic_d G.M G.D G.R G.z U) :
    _root_.WellFounded (G.quotientWorld U).mem := by
  obtain ⟨e,m,_⟩ := G.name_evaluation g
  exact Subrelation.wf (fun {x y} => (m x y).mp) (InvImage.wf e (G.extension_wf U))

end

/-! The quotient formulation has exactly the carrier required
by the existing library of cardinal invariants. Apply the closed
truth lemma to the original four sentences. -/
section
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Forcing.Boolean (Name Reads)

open TopologicalSpace Cardinal SetIdeal Invariants

open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal

open YesMetaZFC.Model.Forcing

variable {B : Type} [CompleteBooleanAlgebra B] (G : ReflectedGround B) {U : G.M.Domain → Prop}

theorem ReflectedGround.quotient_satisfies (g : Generic_d G.M G.D G.R G.z U)
    {s : Sentence} (h : Boolean.sentence B s = ⊤) :
    (G.quotientWorld U).SatisfiesSentence s := by
  obtain ⟨p,hp⟩ := g.inhabited
  obtain ⟨m,n⟩ := g.proper p hp
  exact force_closed_at G.zfc G.conditions g hp s (Definable.nilEnv p)
    (G.force_top h _ p m n)

theorem ReflectedGround.quotient_spectrum (H : ReflectedGround SpectrumAlgebra)
    {F : H.M.Domain → Prop} (g : Generic_d H.M H.D H.R H.z F) :
    (H.quotientWorld F).Models spectrumTheory := by
  have z := preserves_zfc_l H.conditions H.zfc g
  refine ⟨z.1,fun σ k => ?_⟩
  rcases k with rfl | rfl | rfl | rfl | k
  · exact H.quotient_satisfies g product_measure_top
  · exact H.quotient_satisfies g product_chart_top
  · exact H.quotient_satisfies g product_minimum_top
  · exact H.quotient_satisfies g product_project_top
  exact z.2 σ k

theorem StandardWorld.last_two (V : StandardWorld.{1}) {η}
    (ct : V.model.IsCardinalOf V.pairing η V.P)
    (h : V.model.SatisfiesSentence measureSeparation) :
    CantorMass.Cof_d V.pairing V.w V.P η ∧ Boolean.DomAt_d V.pairing V.w η := by
  rw [Structure.satisfiesSentence_iff] at h
  let ρ := Definable.nilEnv V.w
  obtain ⟨w,P,a,k,c,⟨o,p,_,_,_,cc⟩,_,_,_,_,_,_,s,t⟩ :=
    (measureSeparation_sat_l V.pairing V.extensional ρ).mp (h ρ.free)
  have e := V.only_omega o
  subst w
  have space : P = V.P := V.extensional.eq_of_same_members _ _ fun i =>
    (p i).trans (V.windows.2.1 i).symm
  subst P
  have l := V.cardinal_sub ct.1 cc.1.1
    (CantorMass.trans V.zfc (V.cardinal_maps ct).1 (V.cardinal_maps cc).2)
  have d := V.height_eq (V.cardinal_maps ct).2 ct.1.1 cc l
  subst c
  exact ⟨s,t⟩

end

/-! Unpack both witnesses at the very same first uncountable
cardinal. The union may be an arbitrary set of reals. No measurability
of its members is assumed. -/
section
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Forcing.Boolean (Name Reads)

open TopologicalSpace Cardinal SetIdeal Invariants

open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal

open YesMetaZFC.Model.Forcing

theorem Ruler.spectrum_families {V : StandardWorld.{1}} (r : Ruler V)
    (h : V.model.SatisfiesSentence minimumSpectrum)
    (laws : V.model.SatisfiesSentence measureSeparation)
    (slice : V.model.SatisfiesSentence sliceWindow) :
    ∃ κ δ η, V.model.IsHartogsNumber V.pairing κ V.w ∧
        V.model.IsHartogsNumber V.pairing δ κ ∧ V.model.IsHartogsNumber V.pairing η δ ∧
        CantorMass.Add_d V.pairing V.w V.P κ ∧ MeasureAdd_d V.pairing V.w V.P δ ∧
        CantorMass.Non_d V.pairing V.w V.P δ ∧
        V.model.IsCardinalOf V.pairing η V.P ∧ MeasureCov_d V.pairing V.w V.P η ∧
        CantorMass.Cof_d V.pairing V.w V.P η ∧ Boolean.DomAt_d V.pairing V.w η ∧
        V.model.mem κ δ ∧ V.model.mem δ η ∧ V.smallTrace κ δ ∧
        (∃ F, V.atMost F κ ∧
          (∀ X, V.model.mem X F → V.model.MemberSubset X V.P ∧ V.outer cantorHaar (V.traceBits X) = 0) ∧
          0 < V.outer cantorHaar (V.unionOf F)) ∧
        ∀ F, V.atMost F κ → (∀ X, V.model.mem X F → Laws.OuterZero_d V.pairing V.w V.P X) →
          ∀ μ : Measure (ℕ → Bool), IsProbabilityMeasure μ → NoAtoms μ → V.hasMeasure μ →
            V.outer μ (V.unionOf F) = 0 := by
  rw [Structure.satisfiesSentence_iff] at h
  let ρ := Definable.nilEnv V.w
  obtain ⟨w,P,κ,δ,η,m,p,one,two,three,lo,hi,n,ct,cov,l,j⟩ :=
    (minimumSpectrum_sat_l V.pairing V.extensional ρ).mp (h ρ.free)
  have e := V.only_omega m
  subst w
  have space : P = V.P := V.extensional.eq_of_same_members _ _ fun i =>
    (p i).trans (V.windows.2.1 i).symm
  subst P
  have a := (V.library_add _).mp lo
  have b := (r.measure_add_iff _).mp hi
  obtain ⟨F,s,k,g⟩ := a.2.1
  obtain ⟨cof,dom⟩ := V.last_two ct laws
  exact ⟨κ,δ,η,one,two,three,lo,hi,n,ct,cov,cof,dom,l,j,V.read_slice one two slice,
    ⟨F,s,k,pos_iff_ne_zero.mpr g⟩,
    fun H t z => b.closure l t fun X x => (r.outerZero_iff X).mp (z X x)⟩

end

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
