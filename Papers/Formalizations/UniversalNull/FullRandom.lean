import Formalizations.UniversalNull.RandomCompletion
import EDForcing

/-! One and the same full order, its regular-open algebra, measurable
and Borel representatives, and a point escaping every old test. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {A B E F G H I J K L S U W Y z : M.Domain}

open YesMetaZFC.SetTheory.Internal
section
variable (I₀ : kpair_convention_l.Interpretation M)
set_predicate Escapes_d / escapes_m (w E S) in M using I₀ :=
  ⟪∃ x, x ⊆ w ∧ ∀ f ∈ S, ∀ J, ¬ RandomCode.recurs_sat_l(w,E,J,f,x)⟫

set_predicate FullRandom_d / fullRandom_m () bound in M using I₀ :=
  ⟪∀ w P, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    ∃ D V A R z E J S, Full_d(w,P,D,V) ∧ Forest.regular_sat_l(D,V,A,R,z) ∧
      BooleanZF.cba_sat_l(A,R,z) ∧
      (∀ U ∈ A, ∃ X, borel_sat_l(w,P,X) ∧ represents_sat_l(w,P,D,X,U)) ∧
      (∀ X, CantorMass.meas_sat_l(w,P,X) → ∃ U ∈ A, represents_sat_l(w,P,D,X,U)) ∧
      (∀ X Y U W, CantorMass.meas_sat_l(w,P,X) → CantorMass.meas_sat_l(w,P,Y) →
        represents_sat_l(w,P,D,X,U) → represents_sat_l(w,P,D,Y,W) →
        (entry_sat_l(U,W,R) ↔ CantorMass.almost_sat_l(w,P,X,Y))) ∧
      (∀ X, borel_sat_l(w,P,X) → CantorMass.meas_sat_l(w,P,X)) ∧
      RandomCode.alphabet_sat_l(w,E) ∧ RandomCode.partition_sat_l(w,J) ∧
      (∀ f, f ∈ S ↔ Formula.satisfies_isFunctionFromTo_iff(f,w,w)) ∧
      (∀ X, X ⊆ P → (CantorMass.null_sat_l(w,P,X) ↔ ∃ f ∈ S, ∀ x ∈ X,
        RandomCode.recurs_sat_l(w,E,J,f,x))) ∧
      ∀ k r t, check_sat_l(P,w,k) → check_sat_l(P,E,r) → check_sat_l(P,S,t) →
        force_all_anchor_sat_l[⟨escapes_m (.bound 2) (.bound 1) .newest,
          escapes_m_freeClosed _ _ _ rfl rfl rfl⟩] (rowₛ[t,r,k],D,V,D)⟫
end

theoremₛ full_random_in_model (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    FullRandom_d pairs := by
  intro w P hw py
  obtain_dep ⟨D,V,random⟩ := full_order Z hw py
  have O := random.2.2.1
  obtain_dep ⟨A,R,z,fam,empty,ord,alg⟩ := ropen_completion_l zf O
  obtain_dep ⟨E,alpha⟩ := RandomCode.alphabet Z hw
  obtain_dep ⟨J,part⟩ := RandomCode.partition Z hw
  obtainₛ S,space := ⟪w ⟶ w⟫ using pairs
  refine ⟨D,V,A,R,z,E,J,S,random,⟨fam,empty,ord⟩,alg,
    fun U hu => borel_represents Z hw random ((fam U).mp hu),?_,?_,
    fun _ => measurable Z hw py,alpha,part,space,?_,?_⟩
  · intro X mx
    obtainₛ U,cut := ⟪Y ∈ D | CantorMass.almost_sat_l(w,P,Y,X)⟫ using pairs
    exact ⟨U,(fam U).mpr (represents_open Z hw random mx cut),cut⟩
  · intro X Y U W mx my xu yw
    have hu := (fam U).mpr (represents_open Z hw random mx xu)
    have hw' := (fam W).mpr (represents_open Z hw random my yw)
    exact (ord U W).trans (Iff.trans ⟨fun h => h.2.2,fun h => ⟨hu,hw',h⟩⟩
      (represents_order Z hw random mx xu yw))
  · intro X sub
    refine (RandomCode.tests_iff Z hw py alpha part sub).trans ?_
    exact ⟨fun ⟨f,fn,all⟩ => ⟨f,(space f).mpr fn,all⟩,
      fun ⟨f,hf,all⟩ => ⟨f,(space f).mp hf,all⟩⟩
  intro k r t ck cr ct p hp ne
  have top := random.2.1.2.1
  have name {v s} (c : Check_d M P v s) := check_name_l M (check_range_l M zf) top c
  let ρ : Env M 3 := ⟨Surface.sp_cons t (Surface.sp_cons r (Surface.sp_cons k Fin.elim0)),fun _ => D⟩
  apply forces_countable_l O zf enum onto (escapes_m (.bound 2) (.bound 1) .newest)
    (escapes_m_freeClosed _ _ _ rfl rfl rfl) ρ
    (Fin.cases (name ct) (Fin.cases (name cr) (Fin.cases (name ck) (fun i => Fin.elim0 i)))) hp ne
  intro Ω gen gp ξ val
  have gb := gen.upward p P gp top (random.2.2.2.2 p hp)
  have ez := preserves_zfc_l O Z gen
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l O zf gen gb
  let L := extension_l M zf D V D Ω
  let pair := kpair_interpretation_l L ez.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))
  apply (escapes_sat_l pair ez.1 ξ (.bound 2) (.bound 1) .newest).mpr
  change Escapes_d _ (ξ.bound 2) (ξ.bound 1) (ξ.bound 0)
  have ew : ξ.bound 2 = e w := qval_unique_l (val 2) (chk w k ck)
  have ee : ξ.bound 1 = e E := qval_unique_l (val 1) (chk E r cr)
  have es : ξ.bound 0 = e S := qval_unique_l (val 0) (chk S t ct)
  rw [ew,ee,es]
  obtain_dep ⟨G,sub,filter⟩ := Guardrail.Eventual.filter_set Z O gen gb e chk inj full
  obtain_dep ⟨x,xw,_,escape⟩ := read_full Z hw random ez e inj full alpha sub filter
  refine ⟨x,xw,?_⟩
  intro f hf
  obtain ⟨g,hg,rfl⟩ := (full S f).mp hf
  exact escape g ((space g).mp hg)

def fullRandom : Sentence := ⟨fullRandom_m,fullRandom_m_freeClosed⟩

theoremₛ derives_fullRandom : Derives ZFC fullRandom := by
  apply Values.derive_on_countable_grounds
  intro N C enum onto η
  let I₀ := kpair_interpretation_l N C.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l C)))
  exact (fullRandom_sat_l I₀ C.1 (ZFC.models_zf_l C) η).mpr (full_random_in_model C enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
