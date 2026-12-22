import Formalizations.UniversalNull.DiagonalTransport

/-! A named automorphism of the newly computed factor acts under every
first condition. Both image and preimage can be taken in the given pool. -/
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

variable {A B C E F G H I J K L S U W Y v u z : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs

open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
variable {N O e o : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
open Guardrail.Prediction
open YesMetaZFC.SetTheory.Internal

variable {A' T' t' s' q' : M.Domain}
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
  (ord : Cond_order_d M B R B)
local_alias "Ext" => extension_l M zf B R B

variable (M : Structure.{u}) in
set_predicate FibreAut_d / fibreAut_m (B R A T H) in M :=
  ⟪name_sat_l(B,H) ∧ force_all_anchor_sat_l[⟨aut_m (.bound 2) (.bound 1) (.bound 2) .newest,
    aut_m_freeClosed _ _ _ _ rfl rfl rfl rfl⟩] (rowₛ[H,T,A],B,R,B)⟫

variable (top : ∀ p, M.mem p B → ent p b R) (names : FactorNames_d M B R A T t)
    (pool : Name_pool_d M B A t W) (step : Two_step_d M B R B b A T W C S)
    (aut : Aut_d M B R B g) (motion : FibreAut_d M B R A T H)

include Z ord motion in
theoremₛ aut_value {Ω : M.Domain → Prop} (gen : Generic_d M B R B Ω)
    {a l h : (Ext Ω).Domain} (va : Qval_d M B R B Ω A a)
    (vt : Qval_d M B R B Ω T l) (vh : Qval_d M B R B Ω H h) :
    Aut_d (Ext Ω) a l a h := by
  obtain_dep ⟨p,gp⟩ := gen.inhabited
  let ρ : Env M 3 := ⟨Surface.sp_cons H (Surface.sp_cons T (Surface.sp_cons A Fin.elim0)),fun _ => B⟩
  let η : Env (Ext Ω) 3 := ⟨Surface.sp_cons h (Surface.sp_cons l (Surface.sp_cons a Fin.elim0)),fun _ => a⟩
  have vals : ∀ i, Qval_d M B R B Ω (ρ.bound i) (η.bound i) :=
    Fin.cases vh (Fin.cases vt (Fin.cases va (fun i => Fin.elim0 i)))
  exact (aut_sat_l (preserves_zfc_l ord Z gen).1 η (.bound 2) (.bound 1) (.bound 2) .newest).mp
    ((forcing_closed_truth_l zf ord gen (aut_m (.bound 2) (.bound 1) (.bound 2) .newest)
      (aut_m_freeClosed _ _ _ _ rfl rfl rfl rfl) ρ η vals).mp ⟨p,gp,motion.2 p
        (gen.proper p gp).1 (gen.proper p gp).2⟩)

variable (na : Name_d M B A) (nt : Name_d M B T)

include Z ord motion na nt enum onto in
theoremₛ aut_order_of_names (hp : M.mem p B) (ns : Name_d M B s) (nu : Name_d M B u)
    (nv : Name_d M B v) (nr : Name_d M B r)
    (sv : Rel_force_d M B R B H p s v) (ur : Rel_force_d M B R B H p u r) :
    Rel_force_d M B R B T p s u ↔ Rel_force_d M B R B T p v r := by
  constructor
  · intro le
    apply forced_relation Z enum onto ord hp nt nv nr
    intro Ω gen gp x y l vx vy vl
    obtain_dep ⟨a,va⟩ := name_value_l (R := R) (z := B) (U := Ω) na
    obtain_dep ⟨h,vh⟩ := name_value_l (R := R) (z := B) (U := Ω) motion.1
    obtain_dep ⟨d,vd⟩ := name_value_l (R := R) (z := B) (U := Ω) ns
    obtain_dep ⟨e,ve⟩ := name_value_l (R := R) (z := B) (U := Ω) nu
    exact ((aut_value Z ord motion gen va vl vh).order d e x y
      ((rel_force_truth_l ord zf gen vd vx vh).mp ⟨p,gp,sv⟩)
      ((rel_force_truth_l ord zf gen ve vy vh).mp ⟨p,gp,ur⟩)).mp
        ((rel_force_truth_l ord zf gen vd ve vl).mp ⟨p,gp,le⟩)
  intro le
  apply forced_relation Z enum onto ord hp nt ns nu
  intro Ω gen gp x y l vx vy vl
  obtain_dep ⟨a,va⟩ := name_value_l (R := R) (z := B) (U := Ω) na
  obtain_dep ⟨h,vh⟩ := name_value_l (R := R) (z := B) (U := Ω) motion.1
  obtain_dep ⟨d,vd⟩ := name_value_l (R := R) (z := B) (U := Ω) nv
  obtain_dep ⟨e,ve⟩ := name_value_l (R := R) (z := B) (U := Ω) nr
  exact ((aut_value Z ord motion gen va vl vh).order x y d e
    ((rel_force_truth_l ord zf gen vx vd vh).mp ⟨p,gp,sv⟩)
    ((rel_force_truth_l ord zf gen vy ve vh).mp ⟨p,gp,ur⟩)).mpr
      ((rel_force_truth_l ord zf gen vd ve vl).mp ⟨p,gp,le⟩)

include Z ord motion names enum onto in
theoremₛ aut_order (hp : M.mem p B) (ns : Name_d M B s) (nu : Name_d M B u)
    (nv : Name_d M B v) (nr : Name_d M B r)
    (sv : Rel_force_d M B R B H p s v) (ur : Rel_force_d M B R B H p u r) :
    Rel_force_d M B R B T p s u ↔ Rel_force_d M B R B T p v r :=
  aut_order_of_names Z enum onto ord motion names.1 names.2.1 hp ns nu nv nr sv ur

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
