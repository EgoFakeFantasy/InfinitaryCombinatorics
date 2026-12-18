import RectangleProducts

/-! A single name for the coordinate filters and its evaluation in the terminal extension. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Matrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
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

variable {B' R' C' J' D' V' E' I' F' G' H' K' S' U' X' Y' : M.Domain}
section
variable (M : Structure.{u})

set_predicate Mark_d / mark_m (γ P b t s x) in M :=
  ⟪∃ i ∈ γ, ∃ p ∈ P, ∃ z, kpair_sat_l(z,i,p) ∧ check_sat_l(b,z,s) ∧ Slot_d(i,b,t,b,p,x)⟫

set_predicate CoordinateName_d / coordinateName_m (γ P b t D f) in M :=
  ⟪name_sat_l(D,f) ∧ ∀ s x, entry_sat_l(s,x,f) ↔ x ∈ D ∧ Mark_d(γ,P,b,t,s,x)⟫
end

include Z in
/-- One ground name for the entire relation of coordinates
and conditions. It is independent of the smaller row used
subsequently to prove genericity. -/
theoremₛ coordinate_name (hb : M.mem b D) (γ P t : M.Domain) :
    ∃ f, CoordinateName_d M γ P b t D f := by
  obtainₛ X,prod := ⟪γ × P⟫ using pairs
  obtain_dep ⟨S,members,names⟩ := check_image_l zf hb X
  let ρ := ((((Definable.nilEnv b).push γ).push P).push b).push t
  let φ : BinarySchema 4 := {
    code := closedₛ mark_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel s x : φ.denote ρ s x ↔ Mark_d M γ P b t s x :=
    readₛ mark_sat_l M Z.1 ((ρ.push s).push x)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨f,nf,_,edge⟩ := name_comp_l M zf φ ρ D S names
  refine ⟨f,nf,fun s x => (edge s x).trans ?_⟩
  refine ⟨fun h => ⟨h.2.1,(rel s x).mp h.2.2⟩,fun h => ⟨?_,h.1,(rel s x).mpr h.2⟩⟩
  obtain_dep ⟨i,hi,p,hp,z,key,c,_⟩ := h.2
  exact (members s).mpr ⟨z,(prod z).mpr ⟨i,hi,p,hp,key⟩,c⟩

variable (row : Row_stage_d M γ D V b) (gen : Generic_d M D V D Ω)
    (e : M.Domain → (large).Domain)
    (chk : ∀ a t, Check_d M b a t → Qval_d M D V D Ω t (e a))
    (full : ∀ a y, y ∈ e a ↔ ∃ z, M.mem z a ∧ e z = y)
    (inj : Function.Injective e)
include row gen chk full

/-- Exact evaluation, including the converse for arbitrary
arguments of the extension, without a standardness assumption. -/
theoremₛ coordinate_value (nf : CoordinateName_d M γ P b t D f)
    {H : (large).Domain} (vf : Qval_d M D V D Ω f H) (a y : (large).Domain) :
    Entry_d (large) a y H ↔ ∃ i, M.mem i γ ∧ e i = a ∧
      CheckedFilter (N := large) e P (Coordinate M i b t Ω) y := by
  constructor
  · rintro ⟨u,pair,hu⟩
    obtain_dep ⟨s,x,key,gx,vs⟩ := (qval_mem_l row.order zf gen vf).mp hu
    obtain_dep ⟨_,i,hi,p,hp,z,tag,cs,slot⟩ := (nf.2 s x).mp key
    have eq := qval_unique_l (chk z s cs) vs
    subst u
    obtain ⟨rfl,rfl⟩ := kpair_injective_l (large) (image_kpair_l e full tag) pair
    exact ⟨i,hi,rfl,p,⟨hp,x,slot,gx⟩,rfl⟩
  rintro ⟨i,hi,rfl,p,⟨hp,x,slot,gx⟩,rfl⟩
  obtain_dep ⟨z,pair⟩ := pairs.total i p
  obtain_dep ⟨s,cs,_⟩ := zf_check_l M zf row.base z
  exact ⟨e z,image_kpair_l e full pair,(qval_mem_l row.order zf gen vf).mpr
    ⟨s,x,(nf.2 s x).mpr ⟨(gen.proper _ gx).1,i,hi,p,hp,z,pair,cs,slot⟩,gx,chk z s cs⟩⟩

end Matrix
end InfinitaryCombinatorics.CountableSupport
