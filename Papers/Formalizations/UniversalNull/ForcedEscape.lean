import Formalizations.UniversalNull.LocalEscape
import Formalizations.UniversalNull.Ground

/-! The old Baire space is fixed before choosing the small algebra.
Thus different slaloms can be read in different subalgebras. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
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
open Birth Guardrail.Prediction
variable {C O N v u o : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "fin" => Finite_d pairs w
local_alias "prod" => M.IsCartesianProduct pairs

open Insertion

theoremₛ positive_panel (part : PositivePart_d M B R z D V)
    (panel : Panel_d pairs B R z J F) (pos : Positive_d pairs w B z L F) :
    DirectedPanel_d M D V J F ∧ Positive_d pairs w D D L F := by
  obtain_dep ⟨_,_,ff,states⟩ := panel
  refine ⟨?_,fun p hp _ => pos p ((part.1 p).mp hp).1 ((part.1 p).mp hp).2⟩
  intro j hj
  obtain_dep ⟨U,_,ju⟩ := ff.2.2 j hj
  obtain_dep ⟨ub,nz,ne,dir⟩ := (states j U ju).1
  have sub : M.MemberSubset U D :=
    fun p hp => (part.1 p).mpr ⟨ub p hp,fun e => nz (e ▸ hp)⟩
  refine ⟨U,ju,⟨sub,fun h => KP.mem_irrefl_d kp D (sub D h),ne,?_⟩,
    fun W jw => ff.1.2 j W U jw ju⟩
  intro x hx y hy
  obtain_dep ⟨d,hd,dx,dy⟩ := dir x hx y hy
  exact ⟨d,hd,(part.2 d x).mpr ⟨sub d hd,sub x hx,dx⟩,
    (part.2 d y).mpr ⟨sub d hd,sub y hy,dy⟩⟩

variable (M : Structure.{u}) in
set_predicate ForcesEscape_d / forcesEscape_m (A w D V b) in M :=
  ⟪∃ l k, check_sat_l(b,A,l) ∧ check_sat_l(b,w,k) ∧
    force_all_anchor_sat_l[⟨oldEscape_m,oldEscape_m_freeClosed⟩] (rowₛ[l,k],D,V,D)⟫

theoremₛ force_escape (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega w) (space : M.IsFunctionSpace pairs A w w)
    (ord : Cond_order_d M D V D) (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
    (panel : DirectedPanel_d M D V J F) (tr : Trials_d pairs w J I L)
    (pos : Positive_d pairs w D D L F) :
    ForcesEscape_d M A w D V b := by
  obtain_dep ⟨l,cl,nl,_⟩ := zf_check_l M zf hb A
  obtain_dep ⟨k,ck,nk,_⟩ := zf_check_l M zf hb w
  refine ⟨l,k,cl,ck,?_⟩
  intro p hp ne
  apply forces_countable_l ord zf enum onto oldEscape_m oldEscape_m_freeClosed _
    (Fin.cases nl (Fin.cases nk (fun i => i.elim0))) hp ne
  intro Ω gen gp ξ val
  have ez := preserves_zfc_l ord Z gen
  obtain_dep ⟨e,chk,all,inj⟩ := check_map_l ord zf gen (gen.upward p b gp hb (top p hp))
  have ea : ξ.bound 0 = e A := qval_unique_l (val 0) (chk A l cl)
  have ew : ξ.bound 1 = e w := qval_unique_l (val 1) (chk w k ck)
  apply (oldEscape_sat_l (pairing ez) ez.1 ξ).mpr
  change OldEscape_d _ (ξ.bound 0) (ξ.bound 1)
  rw [ea,ew]
  exact old_escape Z enum onto hw ord hb top panel tr pos gen e chk all inj space

theoremₛ baire_size (level : Ground.Level_d pairs w a) (space : M.IsFunctionSpace pairs A w w) :
    card A a := by
  obtainₛ E,larger := ⟪w ⟶ a⟫ using pairs
  have sub := level.1.1.1.transitive.memberSubset level.1.2.1
  refine CantorMass.trans Z (inc Z ?_) (level.2.2 w E (CantorMass.refl Z w) larger)
  intro g hg
  have fg := (space g).mp hg
  refine (larger g).mpr ⟨fg.1,fg.2.1,?_⟩
  intro i hi
  obtain_dep ⟨j,hj,ij⟩ := fg.2.2 i hi
  exact ⟨j,sub j hj,ij⟩

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate CommonFamily_d / commonFamily_m () bound in M using I₀ :=
  ⟪∀ w a, Formula.satisfies_isOmega_iff(w) → Ground.level_sat_l(w,a) →
    ∃ A, Formula.satisfies_isFunctionSpace_iff(A,w,w) ∧
      Formula.satisfies_cardinalLessOrEqual_iff(A,a) ∧
      ∀ B R z J F I L b D V, BooleanZF.cba_sat_l(B,R,z) →
        panel_sat_l(B,R,z,J,F) → trials_sat_l(w,J,I,L) → Samples.positive_sat_l(w,B,z,L,F) →
        positivePart_sat_l(B,R,z,D,V) → b ∈ D → (∀ p ∈ B, entry_sat_l(p,b,R)) →
        cond_order_sat_l(D,V,D) ∧ forcesEscape_sat_l(A,w,D,V,b)⟫

theoremₛ common_family (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    CommonFamily_d pairs := by
  intro w a hw level
  obtainₛ A,space := ⟪w ⟶ w⟫ using pairs
  refine ⟨A,space,baire_size Z level space,?_⟩
  intro B R z J F I L b D V alg panel tr pos part hb top
  have ord := part_order Z alg (U := B) (fun _ h => h) part
  obtain ⟨pd,healthy⟩ := positive_panel Z part panel pos
  exact ⟨ord,force_escape Z enum onto hw space ord hb
    (fun p hp => (part.2 p b).mpr ⟨hp,hb,top p ((part.1 p).mp hp).1⟩) pd tr healthy⟩

def commonFamily : Sentence := ⟨commonFamily_m,commonFamily_m_freeClosed⟩

theoremₛ derives_commonFamily : Derives ZFC commonFamily := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (commonFamily_sat_l (pairing z) z.1 η).mpr (common_family z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
