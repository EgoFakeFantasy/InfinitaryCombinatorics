import MixedChoice

/-! The cofinal column gives the second eventual-difference tail. Evaluate the existing AtStage formula in the terminal model. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Preliminary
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
variable {π ℓ ν₀ ν₁ ν₂ ν₃ θ₀ θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ θ₇ : M.Domain}
open Bookkeeping
local_alias "key" => Matrix.Triple_d M
variable {P₀ R₀ T₀ B₀ A₀ Q₀ F₀ V₀ D₀ G₀ S₀ W₀ U₀ J₀ K₀ X₀ Y₀ L₀ H₀ N₀ E₀ : M.Domain}
variable (row : Frame pairs w α μ ν θ ρ ℓ c N b π δ L P o Y A H W E T Q B J g R t K Q₀ L₀ S F G)
include row
variable (hd : ent π D F) (hv : ent π V G)
    (gen : Generic_d M D V D Ω) (ez : (large).Models ZFC)
    (e : M.Domain → (large).Domain) (chk : ∀ a s, Check_d M b a s → Qval_d M D V D Ω s (e a))
    (full : ∀ a y, y ∈ e a ↔ ∃ z, M.mem z a ∧ e z = y)
    (inj : Function.Injective e)
include hd hv gen chk full inj ez

theoremₛ Frame.short_tail :
    Prediction.Tail (pairing ez)
      (WidthCoding.functions (pairing ez) (e w) (fun x y => ¬ Stem.Matches_d (large) (e w) x y))
      (e μ) := by
  have co := row.plan.2.2.1
  have fn := co.isSetFunctionFromTo
  have mem {a b} : e a ∈ e b ↔ M.mem a b := image_member_l e inj full
  have edge := image_entry_iff_l e inj full (KP.exists_pair kp) ez.1
  have rect : (large).IsCartesianProduct (pairing ez) (e N) (e w) (e w) :=
    image_product_l e inj full row.box
  obtain_dep ⟨C₁,T₁,read⟩ := stage_formula Z row.sys co.1.1 hd hv gen e chk full inj N
  apply stage_tail ez (N := e N) (F := e F) (C := C₁) (T := T₁) (g := e g)
  · intro j' hj'
    obtain ⟨j,hj,rfl⟩ := (full μ j').mp hj'
    obtain_dep ⟨i,hi,ji⟩ := fn.2.2 j hj
    obtain_dep ⟨B',R',hb,hr⟩ := prefix_rows Z row.sys hd hi
    obtain_dep ⟨x,fx,win⟩ := Frame.match_prefix Z row hd hv gen ez e chk hi
      (Frame.cofinal Z row ji) hb hr
    refine ⟨x,fx,?_⟩
    intro k jk y fy seen
    have eq := (image_function_l (hEN := ez.1) (hPN := KP.exists_pair
      (ZF.modelsKP (ZFC.models_zf_l ez))) e inj full fn).1.2 _ _ _ jk ((edge _ _ _).mp ji)
    subst k
    exact win y fy ((read i B' R' hi hb hr y (graph_sub ez rect fy)).mp seen)
  intro y fy
  have sub := graph_sub ez rect fy
  obtain_dep ⟨i,hi,late⟩ := Frame.late Z row hd hv gen e chk full sub
  obtainₛ U,ran := ⟪ranₛ(g)⟫
  obtain_dep ⟨k,ku,ik⟩ := ((co.range_isCofinalSubset Z.1 ran).2.2 i).mp hi
  obtain_dep ⟨a,ak⟩ := (ran k).mp ku
  have ha := fn.input_mem_of_pairMember ak
  refine ⟨e a,mem.mpr ha,?_⟩
  intro j' hj' aj
  obtain ⟨j,hj,rfl⟩ := (full μ j').mp hj'
  obtain_dep ⟨l,hl,jl⟩ := fn.2.2 j hj
  have il := (co.1.1.mem hl).transitive k (co.2.1.2 a ha j hj (mem.mp aj) k l ak jl) i ik
  obtain_dep ⟨B',R',hb,hr⟩ := prefix_rows Z row.sys hd hl
  exact ⟨e l,(edge _ _ _).mp jl,(read l B' R' hl hb hr y sub).mpr (late l hl il B' hb)⟩

end Guardrail.Preliminary
end InfinitaryCombinatorics.CountableSupport
