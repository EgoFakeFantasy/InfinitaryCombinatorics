import Formalizations.UniversalNull.ForceMajority
import Formalizations.UniversalNull.MassDecision
import Formalizations.UniversalNull.SampleInvariant

/-! Compare readings on matched two-step conditions. The first
coordinate deciding the test may be strictly stronger than the
first coordinate of the original two-step condition. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
variable {N O C e o u v : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
variable {α β γ δ : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open InfinitaryCombinatorics.Formalizations.UniversalNull.Support
open RandomInput Insertion
variable {f₁ f₂ f₃ g₁ g₂ g₃ H₁ H₂ H₃ h₁ h₂ h₃ u₁ u₂ u₃ π ψ : M.Domain}
variable {a₀ a₁ c₀ c₁ k₀ k₁ i₀ i₁ n₀ n₁ x₀ x₁ y₀ y₁ : M.Domain}
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega w) (py : pow P w) (sys : System_d pairs w P X K L a B R)
    (ord : Cond_order_d M B R B) (top : ∀ p, M.mem p B → ent p b R)
    (names : FactorNames_d M B R A T t) (pool : Name_pool_d M B A t W)
    (step : Two_step_d M B R B b A T W C S)
    (big : Cond_order_d M C S C) (reg : Forest.Regular_d M C S D V z)
    (fixed : ∀ f g, Reorders_d M w P B R f g → ent b b g)
    (fam : Family_d pairs w P X F) (book : SpatialBook_d pairs w P F π)
variable {r₀ r₁ J₀ : M.Domain}
    (aut : Aut_d M B R B g) (fix : ent b b g)
    (adm : Admissible_d pairs w P h l)
    (cf : Check_d M b h d) (named : NamedSpatial_d M B R A T d H)
    (cu : Clopen_d M w P U) (pre : Pre_d M P h U J)
    (forth : TailMap_d M w J h) (back : TailMap_d M w U l)
local_alias "Ext" => extension_l M zf B R B
include Z enum onto hw py ord top names step aut fix adm cf named cu pre forth back

theoremₛ match_majority (xy : Match_d M B R C g H x y) (xp : KPair_d M x p s)
    (yq : KPair_d M y q u) (lift : ent r₀ r₁ g) (rq : ent r₁ q R) :
    MajorityAt_d M B R b w U r₀ s ↔ MajorityAt_d M B R b w J r₁ u := by
  obtain_dep ⟨hx,hy,p',s₁,q',u₁,v,xp',yq',pq,sv,vu⟩ := xy
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M xp xp'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M yq yq'
  have ns : Name_d M B s := ⟨W,((two_step_mem_l step xp).mp hx).1,step.closed⟩
  have nu : Name_d M B u := ⟨W,((two_step_mem_l step yq).mp hy).1,step.closed⟩
  have nv := nmap_name_l M zf (fun a c e => (aut.domain a c e).2) sv
  have hr := (aut.domain r₀ r₁ lift).2
  have hq := (aut.domain p q pq).2
  have compare {Ω} (gen : Generic_d M B R B Ω) (gr : Ω r₁)
      (ι : M.Domain → (Ext Ω).Domain)
      (chk : ∀ x t, Check_d M b x t → Qval_d M B R B Ω t (ι x))
      (inj : Function.Injective ι)
      (all : ∀ q v, (Ext Ω).mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
      {v' u'} (vV : Qval_d M B R B Ω v v') (vU : Qval_d M B R B Ω u u') :
      Majority_d (pairing (preserves_zfc_l ord Z gen)) (ι w) (ι U) v' ↔
      Majority_d (pairing (preserves_zfc_l ord Z gen)) (ι w) (ι J) u' := by
    obtain_dep ⟨A',vA⟩ := name_value_l (R := R) (z := B) (U := Ω) names.1
    obtain_dep ⟨T',vT⟩ := name_value_l (R := R) (z := B) (U := Ω) names.2.1
    obtain_dep ⟨P',vP⟩ := name_value_l (R := R) (z := B) (U := Ω) names.2.2.1
    obtain_dep ⟨H',vH⟩ := name_value_l (R := R) (z := B) (U := Ω) named.2.1
    have act := spatial_value Z ord named gen vA vT (chk h d cf) vH
    have rand := read_full_random Z ord gen ι hw py names inj all hr gr vA vT vP
    have rel := (rel_force_truth_l ord zf gen vV vU vH).mp ⟨q,gen.upward r₁ q gr hq rq,vu⟩
    have both := carry_majorities Z hw py (preserves_zfc_l ord Z gen) ι inj all adm cu pre forth
      rand act rel
    exact ⟨both.1,both.2 back⟩
  rw [aut_majority_at Z aut fix lift ns sv]
  constructor
  · intro old
    apply majority_at Z enum onto ord step.base top hr nu
    intro Ω gen gr ι chk inj all u' vU
    obtain_dep ⟨v',vV⟩ := name_value_l (R := R) (z := B) (U := Ω) nv
    exact (compare gen gr ι chk inj all vV vU).mp
      ((majority_truth Z ord step.base gen ι chk vV).mp ⟨r₁,gr,old⟩)
  intro new
  apply majority_at Z enum onto ord step.base top hr nv
  intro Ω gen gr ι chk inj all v' vV
  obtain_dep ⟨u',vU⟩ := name_value_l (R := R) (z := B) (U := Ω) nu
  exact (compare gen gr ι chk inj all vV vU).mpr
    ((majority_truth Z ord step.base gen ι chk vU).mp ⟨r₁,gr,new⟩)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
