import Formalizations.UniversalNull.ImageTests
import Formalizations.UniversalNull.ReadRating
import Formalizations.UniversalNull.MaskedOrder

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
open Forest Insertion
variable (od : Cond_order_d M D V D) (oc : Cond_order_d M C S C)
    (pr : Projection_d pairs C S D V f)
    {Ω : M.Domain → Prop} (gen : Generic_d M D V D Ω)
open Samples Samples.Pricing
variable (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
local_alias "atD" => extension_l M zf D V D
local_alias "interp" => fun {N₁ : Structure.{u}} (zz : N₁.Models ZFC) =>
  kpair_interpretation_l N₁ zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
local_alias "valD" => Qval_d M D V D
local_alias "ezD" => preserves_zfc_l od Z
local_alias "chkD" => fun Ω (e : M.Domain → (atD Ω).Domain) =>
  ∀ x s, Check_d M b x s → Qval_d M D V D Ω s (e x)
variable (ou : Cond_order_d M U T U) (pg : Projection_d pairs U T D V g)
    (nt : Name_d M D t) (enum : Nat → M.Domain) (onto : Function.Surjective enum)
local_alias "liveC" => Accepted M f
local_alias "liveU" => Accepted M g

section
variable (M : Structure.{u})
set_predicate RowsOn_d / rowsOn_m (U T C S H) in M :=
  ⟪∃ R V, restricted_sat_l(U,T,R) ∧ cond_order_sat_l(U,R,U) ∧
    restricted_sat_l(C,S,V) ∧ cond_order_sat_l(C,V,C) ∧ closedRows_sat_l(U,R,C,V,H)⟫
set_predicate RowTest_d / rowTest_m (H U T C S) bound in M :=
  ⟪rowsOn_sat_l(U,T,C,S,H)⟫
set_predicate ForcedRows_d / forcedRows_m (D V b U T g C S f t) in M :=
  ⟪name_sat_l(D,t) ∧ ∃ W k X s, fibreName_sat_l(D,b,g,W) ∧ check_sat_l(b,T,k) ∧
    fibreName_sat_l(D,b,f,X) ∧ check_sat_l(b,S,s) ∧
    force_all_anchor_sat_l[⟨rowTest_m,rowTest_m_freeClosed⟩] (rowₛ[t,W,k,X,s],D,V,D)⟫
end

def RowView (b U T g C S f t : M.Domain) : Prop :=
  ∀ Ω, Generic_d M D V D Ω → ∀ e : M.Domain → (atD Ω).Domain, chkD Ω e →
    Function.Injective e → (∀ x y, (atD Ω).mem y (e x) ↔ ∃ p, M.mem p x ∧ e p = y) →
    ∀ W, (∀ y, (atD Ω).mem y W ↔ ∃ u, M.mem u U ∧ liveU Ω u ∧ e u = y) →
    ∀ X, (∀ y, (atD Ω).mem y X ↔ ∃ p, M.mem p C ∧ liveC Ω p ∧ e p = y) →
    ∀ H, valD Ω t H → RowsOn_d (atD Ω) W (e T) X (e S) H

include od pr hb top pg in
theoremₛ read_rows (fr : ForcedRows_d M D V b U T g C S f t) : RowView Z b U T g C S f t (D := D) (V := V) := by
  obtain_dep ⟨_,W,k,X,s,nw,ck,nx,cs,force⟩ := fr
  intro Ω gs e chk _ _ W' dst X' src H' vt
  obtain_dep ⟨p,gp⟩ := gs.inhabited
  have gb := gs.upward _ _ gp hb (top _ (gs.proper _ gp).1)
  obtain_dep ⟨Y,vw⟩ := name_value_l (R := V) (z := D) (U := Ω) nw.1
  obtain_dep ⟨A,vx⟩ := name_value_l (R := V) (z := D) (U := Ω) nx.1
  have ez := ezD gs
  have eq : Y = W' := ez.1.eq_of_same_members _ _ fun y =>
    (rating_domain Z od gs hb e chk (fun _ _ h => pg.1.input_mem_of_pairMember h) nw vw y).trans (dst y).symm
  have eq' : A = X' := ez.1.eq_of_same_members _ _ fun y =>
    (rating_domain Z od gs hb e chk (fun _ _ h => pr.1.input_mem_of_pairMember h) nx vx y).trans (src y).symm
  subst Y A
  let ρ : Env M 5 := ⟨Surface.sp_cons t (Surface.sp_cons W (Surface.sp_cons k (Surface.sp_cons X (Surface.sp_cons s (Fin.elim0))))),fun _ => D⟩
  let η : Env (atD Ω) 5 := ⟨Surface.sp_cons H' (Surface.sp_cons W' (Surface.sp_cons (e T) (Surface.sp_cons X' (Surface.sp_cons (e S) (Fin.elim0))))),fun _ => W'⟩
  have vals : ∀ i, valD Ω (ρ.bound i) (η.bound i) :=
    Fin.cases vt (Fin.cases vw (Fin.cases (chk _ _ ck) (Fin.cases vx (Fin.cases (chk _ _ cs) (fun i => i.elim0)))))
  have ok := (forcing_closed_truth_l zf od gs rowTest_m rowTest_m_freeClosed ρ η vals).mp
    ⟨b,gb,force b hb (gs.proper _ gb).2⟩
  exact (rowTest_sat_l (atD Ω) ez.1 η).mp ok


include od pr hb top pg nt enum onto in
theoremₛ force_rows (view : RowView Z b U T g C S f t (D := D) (V := V)) :
    ForcedRows_d M D V b U T g C S f t := by
  obtain_dep ⟨W,nw⟩ := fibre_name Z pg hb
  obtain_dep ⟨X,nx⟩ := fibre_name Z pr hb
  obtain_dep ⟨k,ck,nk,_⟩ := zf_check_l M zf hb T
  obtain_dep ⟨s,cs,ns,_⟩ := zf_check_l M zf hb S
  refine ⟨nt,W,k,X,s,nw,ck,nx,cs,?_⟩
  let ρ : Env M 5 := ⟨Surface.sp_cons t (Surface.sp_cons W (Surface.sp_cons k (Surface.sp_cons X (Surface.sp_cons s (Fin.elim0))))),fun _ => D⟩
  have names : ∀ i, Name_d M D (ρ.bound i) :=
    Fin.cases nt (Fin.cases nw.1 (Fin.cases nk (Fin.cases nx.1 (Fin.cases ns (fun i => i.elim0)))))
  intro p hp nz
  apply forces_countable_l od zf enum onto rowTest_m rowTest_m_freeClosed ρ names hp nz
  intro Ω gs gp η val
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l od zf gs (gs.upward _ _ gp hb (top _ hp))
  have ez := ezD gs
  apply (rowTest_sat_l (atD Ω) ez.1 η).mpr
  change RowsOn_d (atD Ω) (η.bound 1) (η.bound 2) (η.bound 3) (η.bound 4) (η.bound 0)
  have et : η.bound 2 = e T := qval_unique_l (val 2) (chk _ _ ck)
  have es : η.bound 4 = e S := qval_unique_l (val 4) (chk _ _ cs)
  rw [et,es]
  exact view _ gs e chk inj full _
    (rating_domain Z od gs hb e chk (fun _ _ h => pg.1.input_mem_of_pairMember h) nw (val 1)) _
    (rating_domain Z od gs hb e chk (fun _ _ h => pr.1.input_mem_of_pairMember h) nx (val 3)) _ (val 0)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
