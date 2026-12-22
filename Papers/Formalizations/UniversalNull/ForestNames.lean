import Formalizations.UniversalNull.RelativeStep

/-! The forest chosen in all prefix extensions is expressed by one internal forcing predicate. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P Q f g h x y u v a b i j m n r s t X Y A B V T : M.Domain}
variable {R D k l p q c d A₀ N O C E F G H I J K L S U W z o : M.Domain}
variable {X₀ X₁ Y₀ Y₁ E₀ E₁ W₀ W₁ V₀ V₁ T₀ T₁ u₀ u₁ a₀ a₁ b₀ b₁ c₀ c₁ n₀ n₁ : M.Domain}
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "fn" => M.IsSetFunctionFromTo pairs
open YesMetaZFC.SetTheory.Internal
variable {μ ν ξ η α β γ δ ρ σ τ E₂ X₂ Y₂ K₀ K₁ K₂ A₁ A₂ : M.Domain}
variable {e e₀ e₁ d₀ d₁ t₀ t₁ s₀ s₁ p₀ p₁ q₀ q₁ r₀ r₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)
open Forest RandomInput Insertion
variable (ord : Cond_order_d M v L v) (hd : M.mem d v)
    (top : ∀ p, M.mem p v → ent p d L)
local_alias "At" => extension_l M zf v L v
local_alias "ip" => fun {N : Structure.{u}} (z' : N.Models ZFC) =>
  kpair_interpretation_l N z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z')))

variable (M : Structure.{u}) in
set_predicate ForestNames_d / forestNames_m (w s G R b v L d A T t) in M :=
  ⟪name_sat_l(v,A) ∧ name_sat_l(v,T) ∧ name_sat_l(v,t) ∧
    ∃ w₁ s₁ G₁ R₁ b₁ Y, check_sat_l(d,w,w₁) ∧ check_sat_l(d,s,s₁) ∧
      check_sat_l(d,G,G₁) ∧ check_sat_l(d,R,R₁) ∧ check_sat_l(d,b,b₁) ∧
      gname_sat_l(v,d,Y) ∧ force_all_anchor_sat_l[⟨relativeForest_m,relativeForest_m_freeClosed⟩]
        (rowₛ[t,A,T,w₁,s₁,G₁,R₁,b₁,Y],v,L,v)⟫

include hd top in
theoremₛ force_forest (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (na : Name_d M v A) (nt : Name_d M v T) (nh : Name_d M v t)
    (values : ForestValues Z w s G R b v L d A T t ord) :
    ForestNames_d M w s G R b v L d A T t := by
  obtain_dep ⟨Y,ny⟩ := gname_exists_l zf hd
  obtain_dep ⟨w₁,cw,nw,_⟩ := zf_check_l M zf hd w
  obtain_dep ⟨s₁,cs,ns,_⟩ := zf_check_l M zf hd s
  obtain_dep ⟨G₁,cG,nG,_⟩ := zf_check_l M zf hd G
  obtain_dep ⟨R₁,cR,nR,_⟩ := zf_check_l M zf hd R
  obtain_dep ⟨b₁,cb,nb,_⟩ := zf_check_l M zf hd b
  refine ⟨na,nt,nh,w₁,s₁,G₁,R₁,b₁,Y,cw,cs,cG,cR,cb,ny,?_⟩
  let ρ : Env M 9 := ⟨(Surface.sp_cons t (Surface.sp_cons A (Surface.sp_cons T (Surface.sp_cons w₁ (Surface.sp_cons s₁ (Surface.sp_cons G₁ (Surface.sp_cons R₁ (Surface.sp_cons b₁ (Surface.sp_cons Y Fin.elim0))))))))),fun _ => v⟩
  have names : ∀ i, Name_d M v (ρ.bound i) :=
    (Fin.cases nh (Fin.cases na (Fin.cases nt (Fin.cases nw (Fin.cases ns (Fin.cases nG (Fin.cases nR (Fin.cases nb (Fin.cases ny.1 (fun i => i.elim0))))))))))
  intro p hp nz
  apply forces_countable_l ord zf enum onto relativeForest_m relativeForest_m_freeClosed ρ names hp nz
  intro Γ bg gp ξ val
  have gd := bg.upward _ _ gp hd (top p hp)
  obtain_dep ⟨e,chk,_⟩ := check_map_l ord zf bg gd
  have ez := preserves_zfc_l ord Z bg
  have trace := gname_value_l zf ord bg ny (val 8) e chk
  obtain_dep ⟨Y',gen,law⟩ := values Γ bg gd e chk _ _ _ (val 1) (val 2) (val 0)
  have ey := ez.1.eq_of_same_members (ξ.bound 8) Y' (fun x => (trace x).trans (gen x).symm)
  apply (relativeForest_sat_l (ip ez) ez.1 ξ).mpr
  have ew : ξ.bound 3 = e w := qval_unique_l (val 3) (chk _ _ cw)
  have es : ξ.bound 4 = e s := qval_unique_l (val 4) (chk _ _ cs)
  have eG : ξ.bound 5 = e G := qval_unique_l (val 5) (chk _ _ cG)
  have eR : ξ.bound 6 = e R := qval_unique_l (val 6) (chk _ _ cR)
  have eb : ξ.bound 7 = e b := qval_unique_l (val 7) (chk _ _ cb)
  change RelativeForest_d (ip ez) (ξ.bound 0) (ξ.bound 1) (ξ.bound 2) (ξ.bound 3)
    (ξ.bound 4) (ξ.bound 5) (ξ.bound 6) (ξ.bound 7) (ξ.bound 8)
  rw [ew,es,eG,eR,eb,ey]
  exact law

include hd in
theoremₛ forest_values (names : ForestNames_d M w s G R b v L d A T t) :
    ForestValues Z w s G R b v L d A T t ord := by
  obtain_dep ⟨_,_,_,w₁,s₁,G₁,R₁,b₁,Y,cw,cs,cG,cR,cb,ny,force⟩ := names
  intro Γ bg gd e chk D' J' t' va vt vh
  obtain_dep ⟨Y',vy⟩ := name_value_l (R := L) (z := v) (U := Γ) ny.1
  have trace := gname_value_l zf ord bg ny vy e chk
  let ρ : Env M 9 := ⟨(Surface.sp_cons t (Surface.sp_cons A (Surface.sp_cons T (Surface.sp_cons w₁ (Surface.sp_cons s₁ (Surface.sp_cons G₁ (Surface.sp_cons R₁ (Surface.sp_cons b₁ (Surface.sp_cons Y Fin.elim0))))))))),fun _ => v⟩
  let ξ : Env (At Γ) 9 := ⟨(Surface.sp_cons t' (Surface.sp_cons D' (Surface.sp_cons J' (Surface.sp_cons (e w) (Surface.sp_cons (e s) (Surface.sp_cons (e G) (Surface.sp_cons (e R) (Surface.sp_cons (e b) (Surface.sp_cons Y' Fin.elim0))))))))),fun _ => Y'⟩
  have val : ∀ i, Qval_d M v L v Γ (ρ.bound i) (ξ.bound i) :=
    (Fin.cases vh (Fin.cases va (Fin.cases vt (Fin.cases (chk _ _ cw) (Fin.cases (chk _ _ cs) (Fin.cases (chk _ _ cG) (Fin.cases (chk _ _ cR) (Fin.cases (chk _ _ cb) (Fin.cases vy (fun i => i.elim0))))))))))
  have ez := preserves_zfc_l ord Z bg
  have ok := (forcing_closed_truth_l zf ord bg relativeForest_m relativeForest_m_freeClosed
    ρ ξ val).mp ⟨d,gd,force d hd (proper Z hd)⟩
  exact ⟨Y',trace,(relativeForest_sat_l (ip ez) ez.1 ξ).mp ok⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
