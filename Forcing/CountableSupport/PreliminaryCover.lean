import PreliminaryBounds
import DiagramTransport

/-! Obtain the direct cone from a bound in the actual terminal model. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace DiagramCodes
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
variable (O : order D V D) (gen : Generic_d M D V D Ω)
    (e : M.Domain → (large).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M D V D Ω s (e a))
    (full : ∀ a y, y ∈ e a ↔ ∃ z, M.mem z a ∧ e z = y)
    (inj : Function.Injective e)
include O gen chk full inj
variable (C₀ : (large).Models ZFC)
include C₀
local_alias "op" => kpair_interpretation_l (large) (And.left C₀)
  (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l C₀)))


theoremₛ read_pool (gb : Ω b) (hw : M.IsOmega w) (cc : Ccc_d M pairs w D V D)
    (sn : card N w) (p : Pool_d pairs w b D N P)
    {X : (large).Domain} (px : (large).IsPowerSetOf X (e N)) :
    ∃ f, (large).IsSetFunctionFromTo (op) f (e P) X ∧
      ∀ x, x ∈ X → ∃ i, Entry_d (large) i x f := by
  obtain_dep ⟨u,hu,id⟩ := BaireCategory.identity_map Z (X := P)
    (Q := fun x => M.mem x P) (fun _ => Iff.rfl)
  obtain_dep ⟨v,fv,agree⟩ := Cones.trim Z (X := P) (Y := P) hu
  obtain_dep ⟨f,fn,read⟩ := evaluate Z O gen e chk full inj C₀ gb fv p px
  refine ⟨f,fn,fun x hx => ?_⟩
  obtain_dep ⟨t,nt,vt⟩ := onto Z O gen e chk full hw (gen.proper b gb).1 (omega_size Z hw) cc sn
    ((px x).mp hx)
  have ht := (p t).mpr nt
  obtain_dep ⟨s,_,ts⟩ := fv.2.2 t ht
  have eq := id t s (agree t s ts)
  subst s
  exact ⟨e t,(read t ht x).mpr ⟨t,ts,vt⟩⟩

theoremₛ bound_cone (gb : Ω b) (hw : M.IsOmega w) (cc : Ccc_d M pairs w D V D)
    (sn : card N w) (p : Pool_d pairs w b D N P) (inf : M.IsInfiniteCardinal pairs w β)
    (sub : Subsets_d pairs β P S) (inc : Inclusion_d M S E)
    {ψ : BinarySchema 1} {R₀ : InternalRelation (large)}
    (pres : Presents C₀ ψ (e c) (e N) (e L) R₀)
    (bound : R₀.dual.Below (op) (e β)) :
    RealCone_d (op) ψ (e c) (e N) (e L) (e S) (e E) := by
  obtain_dep ⟨X,px⟩ := ZF.exists_powerSet (ZFC.models_zf_l C₀) (e N)
  obtain_dep ⟨Y,py⟩ := ZF.exists_powerSet (ZFC.models_zf_l C₀) (e L)
  obtain_dep ⟨R,rel⟩ := graph C₀ ψ (e c) X Y
  obtain_dep ⟨f,fn,ontoF⟩ := read_pool Z O gen e chk full inj C₀ gb hw cc sn p px
  have o := image_ordinal_l e inj full Z.1 (internal_foundation_l O zf gen) inf.1.1
  refine ⟨X,Y,R,px,py,rel,cover_cone C₀ o (image_inclusion Z C₀ e inj full inc) ?_ ?_ fn ontoF
    ((pres X Y R px py rel).1.dual.below C₀ o bound)⟩
  · intro A ha
    obtain ⟨U,hu,rfl⟩ := (full S A).mp ha
    obtain_dep ⟨up,g,hg⟩ := (sub U).mp hu
    refine ⟨?_,e g,image_injection_l e inj full hg⟩
    intro i hi
    obtain ⟨j,hj,rfl⟩ := (full U i).mp hi
    exact (image_member_l e inj full).mpr (up j hj)
  intro i hi
  obtain ⟨j,hj,rfl⟩ := (full P i).mp hi
  obtain_dep ⟨U,one,sz⟩ := singleton_small Z hw inf j
  have us := (sub U).mpr ⟨fun x hx => (one x).mp hx ▸ hj,sz⟩
  exact ⟨e U,(image_member_l e inj full).mpr us,(image_member_l e inj full).mpr
    ((one j).mpr rfl)⟩

end DiagramCodes
end InfinitaryCombinatorics.CountableSupport
