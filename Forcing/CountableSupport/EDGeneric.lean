import EDCells

/-! The union of the generic stems in any later model is eventually different from the entire indexed stock, in particular every input real. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Eventual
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
open Stem Localization
variable {K₀ : Structure.{u}} (C₀ : K₀.Models ZFC) (j₀ : M.Domain → K₀.Domain)
    (inj : Function.Injective j₀)
    (full : ∀ a y, K₀.mem y (j₀ a) ↔ ∃ x, M.mem x a ∧ j₀ x = y)
include Z C₀ inj full


theoremₛ generic (hw : M.IsOmega w) (lt : M.mem w μ)
    (ps : Stock_d pairs w μ θ P Y) (ed : Ed_d M D P Q)
    (rows : BaireRows_d pairs w μ D) {G : K₀.Domain}
    (sub : K₀.MemberSubset G (j₀ P)) (gen : Generic_d M P Q P (fun p => K₀.mem (j₀ p) G)) :
    ∃ x, K₀.IsSetFunctionFromTo (pairing C₀) x (j₀ w) (j₀ w) ∧
      ∀ j g, ent j g D → ¬ Matches_d K₀ (j₀ w) x (j₀ g) := by
  have total : ∀ i, M.mem i w → ∃ a, Cell M (fun p => K₀.mem (j₀ p) G) i a := by
    intro i hi
    obtain_dep ⟨p,hp,_,a,s,_,_,⟨v,tag,_⟩,ia⟩ := meet Z hw ps ed rows gen hi lt
    exact ⟨a,p,s,v,hp,tag,ia⟩
  obtain_dep ⟨x,fx,read⟩ := slot_graph_of_cells Z C₀ j₀ inj full sub
    (fun a b => same_digit Z ps ed gen a b) (fun a => (has_digit Z ps gen a).1) total
  refine ⟨x,fx,?_⟩
  intro j g jg matches'
  obtain_dep ⟨_,fn⟩ := rows.1
  have mem {a b} : K₀.mem (j₀ a) (j₀ b) ↔ M.mem a b := image_member_l j₀ inj full
  obtain_dep ⟨n,hn,never⟩ := avoids Z hw ps ed rows gen (fn.input_mem_of_pairMember jg) jg
  obtain_dep ⟨i,hi,ni,a,_,ix,ig⟩ := matches' (j₀ n) (mem.mpr hn)
  obtain_dep ⟨k,y,bit,rfl,rfl⟩ := slot_pull Z C₀ j₀ inj full sub ((read i a).mp ix).2
  exact never k (mem.mp hi) (mem.mp ni) y bit
    ((image_entry_iff_l j₀ inj full (KP.exists_pair kp) C₀.1 k y g).mpr ig)

end Guardrail.Eventual
end InfinitaryCombinatorics.CountableSupport
