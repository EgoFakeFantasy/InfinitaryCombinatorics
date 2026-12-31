import PredictionTrail
import GuardrailSettling
import PredictionRead

/-! Lift compatibility in the prefix extension to one ground refinement of both slots and a prefix decision. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Prediction
open Matrix Submatrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ κ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "order" => Cond_order_d M
local_alias "cmp" => Cmp_d M
variable {Ω : M.Domain → Prop}
local_alias "cut" => fun a => M.mem a B ∧ Ω a
local_alias "small" => extension_l M zf B R B (fun a => M.mem a B ∧ Ω a)
local_alias "large" => extension_l M zf D V D Ω

variable {A' B' R' V' C' D' P' Q' S' T' F' G' X' Y' N' : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs
open FilterZF Stem.Limit
local_alias "mark" => Bounding.Mark_d M
local_alias "key" => Matrix.Triple_d M
local_alias "word" => Stem.Sequence pairs
open Escape
local_alias "says" => Escape.Says_d M
section
variable (M : Structure.{u})
set_predicate Responds_d / responds_m (w κ P Q A L H h d k) in M :=
  ⟪∀ n ∈ w, k ∈ n → ∀ z ∈ P, ∃ v ∈ P, entry_sat_l(v,z,Q) ∧ ∃ y,
    Bounding.mark_sat_l(A,d,n,y) ∧ ∀ i ∈ κ, ∀ u ∈ P,
      entry_sat_l(i,u,h) → Joint_d(P,Q,v,u) →
        ∀ x ∈ w, Matrix.ReadDigit_d(L,H,i,n,x) → x ∈ y⟫

/-- A local response principle. It refers only to the current order,
the test alphabet and a cofinal relation on that order. -/
set_predicate Good_d / good_m (w κ A P Q) in M :=
  ⟪∀ L H, ResistsAt_d(w,κ,A,L,H) → ∀ h, Flood_d(κ,P,h) →
    ∀ d ∈ w, ∀ k ∈ w, ¬ Responds_d(w,κ,P,Q,A,L,H,h,d,k)⟫
end

variable (ext : Extension pairs α β b t P D V B R W)
include ext
variable (gen : Generic_d M D V D Ω)
    (e₀ : M.Domain → (large).Domain)
    (chk : ∀ a t, Check_d M b a t → Qval_d M D V D Ω t (e₀ a))
    (full : ∀ a y, y ∈ e₀ a ↔ ∃ z, M.mem z a ∧ e₀ z = y)
    {Q₀ : (large).Domain} (vq : Qval_d M D V D Ω W Q₀)
include gen chk full vq

theoremₛ join (gp : Ω p) (gr : Ω r) (gs : Ω s) (hx : M.mem x P) (hy : M.mem y P)
    (ax : Matrix.Slot_d M α b t r x a) (cy : Matrix.Slot_d M α b t s y c)
    (compat : Joint_d (large) (e₀ P) Q₀ (e₀ x) (e₀ y)) :
    ∃ v, M.mem v B ∧ ent v p R ∧ ent v a R ∧ ent v c R := by
  obtain_dep ⟨_,cp,named,next⟩ := ext.factor
  have O := ext.row.order
  have hb := ext.row.base
  obtain_dep ⟨z',hz',zx,zy⟩ := compat
  obtain ⟨z,hz,rfl⟩ := (full P z').mp hz'
  obtain_dep ⟨u,gu,ux⟩ := (press_iff Z O hb gen e₀ chk vq).mp zx
  obtain_dep ⟨l,gl,ly⟩ := (press_iff Z O hb gen e₀ chk vq).mp zy
  obtain_dep ⟨m,gm,mr,mu⟩ := gen.directed r u gr gu
  obtain_dep ⟨n,gn,ns,nl⟩ := gen.directed s l gs gl
  obtain_dep ⟨k,gk,km,kn⟩ := gen.directed m n gm gn
  obtain_dep ⟨d,gd,dk,dp⟩ := gen.directed k p gk gp
  have inD {x} (g : Ω x) := (gen.proper x g).1
  have dm := O.trans d k m (inD gd) (inD gk) (inD gm) dk km
  have dn := O.trans d k n (inD gd) (inD gk) (inD gn) dk kn
  have dr := O.trans _ _ _ (inD gd) (inD gm) (inD gr) dm mr
  have ds := O.trans _ _ _ (inD gd) (inD gn) (inD gs) dn ns
  have du := O.trans _ _ _ (inD gd) (inD gm) (inD gu) dm mu
  have dl := O.trans _ _ _ (inD gd) (inD gn) (inD gl) dn nl
  obtain_dep ⟨v,hv,dz⟩ := slot Z ext.row cp next (inD gd) hz
  refine ⟨v,hv,?_,(ext.edge Z (inD gd) (inD gr) hz hx dz ax).mpr
    ⟨dr,press_down Z O hb named.2.1 (inD gu) (inD gd) du ux⟩,
    (ext.edge Z (inD gd) (inD gs) hz hy dz cy).mpr
    ⟨ds,press_down Z O hb named.2.1 (inD gl) (inD gd) dl ly⟩⟩
  obtain_dep ⟨_,_,app⟩ := dz
  have vd := ext.link.below v d hv ⟨(ext.row.rows _ (inD gd)).graph,
    row_append_prefix_l (KP.mem_irrefl_d kp α) (ext.row.rows _ (inD gd)) app⟩
  exact ext.ran.order.trans _ _ _ hv (ext.link.mem _ (inD gd)) (ext.link.mem _ (inD gp)) vd
    ((ext.link.order _ _ (inD gd) (inD gp)).mpr dp)

end Guardrail.Prediction
end InfinitaryCombinatorics.CountableSupport
