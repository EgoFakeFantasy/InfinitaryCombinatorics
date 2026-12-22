import Formalizations.UniversalNull.RandomForcedTrace
import YesMetaZFC.Model.Forcing.TwoStep.Witness

/-! An old nonempty clopen can be imposed without strengthening the first condition. -/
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

section
variable (M : Structure.{u})
set_predicate InsideTree_d / insideTree_m (A w U s) in M :=
  ⟪s ∈ A ∧ ∀ x ∈ s, inTree_sat_l(w,U,x)⟫
end

def insideTree : UnarySchema 3 := {
  code := closedₛ insideTree_m (.bound 3) (.bound 2) (.bound 1) .newest }

theorem insideClosed : insideTree.code.erase.FreeClosed := insideTree.code.closed

section
variable (M : Structure.{u})
attribute [local simp] insideClosed in
set_predicate Rect_d / rect_m (B R A k u p s) in M using (4 : Nat), insideTree.code.erase, insideClosed :=
  ⟪force_at_anchor_sat_l(rowₛ[s,u,k,A],B,R,B,p,B)⟫

set_predicate FactorNames_d / factorNames_m (B R A T t) in M :=
  ⟪name_sat_l(B,A) ∧ name_sat_l(B,T) ∧ name_sat_l(B,t) ∧
    force_all_anchor_sat_l[⟨factor.code.erase,factor.code.closed⟩] (rowₛ[t,A,T],B,R,B)⟫
end

include Z in
theoremₛ read_random (ord : Cond_order_d M B R B) (names : FactorNames_d M B R A T t)
    {Ω : M.Domain → Prop} (gen : Generic_d M B R B Ω) (hp : M.mem p B) (gp : Ω p)
    {A' T' t' : (extension_l M zf B R B Ω).Domain}
    (va : Qval_d M B R B Ω A A') (vt : Qval_d M B R B Ω T T')
    (vh : Qval_d M B R B Ω t t') :
    Factor_d (pairing (preserves_zfc_l ord Z gen)) T' A' t' := by
  let ρ : Env M 3 := ⟨Surface.sp_cons t (Surface.sp_cons A (Surface.sp_cons T Fin.elim0)),fun _ => B⟩
  let ξ : Env (extension_l M zf B R B Ω) 3 :=
    ⟨Surface.sp_cons t' (Surface.sp_cons A' (Surface.sp_cons T' Fin.elim0)),fun _ => A'⟩
  have vals : ∀ i, Qval_d M B R B Ω (ρ.bound i) (ξ.bound i) :=
    Fin.cases vh (Fin.cases va (Fin.cases vt (fun i => Fin.elim0 i)))
  exact (read_factor (preserves_zfc_l ord Z gen) ξ).mp
    ((forcing_closed_truth_l zf ord gen factor.code.erase factor.code.closed ρ ξ vals).mp
      ⟨p,gp,names.2.2.2 p hp (Insertion.proper Z hp)⟩)

include Z in
theoremₛ rectangle (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega w) (py : pow P w) (ord : Cond_order_d M B R B)
    (hb : M.mem b B) (top : ∀ p, M.mem p B → ent p b R)
    (names : FactorNames_d M B R A T t) (pool : Name_pool_d M B A t W)
    (step : Two_step_d M B R B b A T W C S)
    (ck : Check_d M b w k) (nk : Name_d M B k) (cu : Check_d M b U u) (nu : Name_d M B u)
    (cl : Clopen_d M w P U) (pos : ∃ y, M.mem y U) (hp : M.mem p B) :
    ∃ s x, KPair_d M x p s ∧ M.mem x C ∧ Rect_d M B R A k u p s := by
  let ρ : Env M 3 := ⟨Surface.sp_cons u (Surface.sp_cons k (Surface.sp_cons A Fin.elim0)),fun _ => B⟩
  have env : ∀ i, Name_d M B (ρ.bound i) :=
    Fin.cases nu (Fin.cases nk (Fin.cases names.1 (fun i => Fin.elim0 i)))
  have ne := Insertion.proper Z hp
  have ex : Forces_d M B R B
      (.existsE (.conj (.mem .newest (Term.bound (2 : Fin 3)).weaken) insideTree.code.erase)) ρ p := by
    apply forces_countable_l ord zf enum onto
      (.existsE (.conj (.mem .newest (Term.bound (2 : Fin 3)).weaken) insideTree.code.erase))
      ⟨⟨rfl,rfl⟩,insideClosed⟩ ρ env hp ne
    intro Ω gen gp ξ val
    have gb := gen.upward p b gp hb (top p hp)
    obtain_dep ⟨ι,chk,full,inj⟩ := check_map_l ord zf gen gb
    have ez := preserves_zfc_l ord Z gen
    let N := extension_l M zf B R B Ω
    obtain_dep ⟨T',vt⟩ := name_value_l (R := R) (z := B) (U := Ω) names.2.1
    obtain_dep ⟨P',vp⟩ := name_value_l (R := R) (z := B) (U := Ω) names.2.2.1
    obtain_dep ⟨w',hw',random,_⟩ := read_random Z ord names gen hp gp (val 2) vt vp
    have law := checked_law Z ez ι inj full hw py
    have eq := ez.1.eq_of_same_members w' (ι w)
      (fun x => ⟨hw'.2 _ law.1.1 x,law.1.2 _ hw'.1 x⟩)
    subst w'
    have power := random.2.1.1
    obtain_dep ⟨Y,exp,cy,_,ny,_⟩ :=
      (law.2 P' power).2 (ι U) (check_clopen ι inj full cl)
    obtain_dep ⟨y,hy⟩ := pos
    have hy' := (random.1 Y).mpr ⟨meas_open ez law.1 power (open_of_clopen cy),
      ny.mpr ⟨ι y,(image_member_l ι inj full).mpr hy⟩⟩
    refine ⟨Y,hy',?_⟩
    apply (insideTree_sat_l N (ξ.push Y) (.bound 3) (.bound 2) (.bound 1) .newest).mpr
    change InsideTree_d N (ξ.bound 2) (ξ.bound 1) (ξ.bound 0) Y
    have ew : ξ.bound 1 = ι w := qval_unique_l (val 1) (chk w k ck)
    have eu : ξ.bound 0 = ι U := qval_unique_l (val 0) (chk U u cu)
    rw [ew,eu]
    exact ⟨hy',fun x h => ((exp x).mp h).2⟩
  obtain_dep ⟨s,x,_,xs,hx,ok⟩ := two_step_witness_l ord Z insideTree ρ 2 env step pool
    (p := p) ⟨hp,ne,top p hp⟩ ex
  have eq : ρ.push s = (⟨Surface.sp_cons s ρ.bound,fun _ => B⟩ : Env M 4) := by
    rw [Env.mk.injEq]
    exact ⟨funext (Fin.cases rfl (fun _ => rfl)),rfl⟩
  rw [eq] at ok
  exact ⟨s,x,xs,hx,ok⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
