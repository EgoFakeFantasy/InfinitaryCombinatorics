import RestrictedSolution
import SmallGeneric

/-! Decode the guardrail copy and read the common bound for the whole list in the terminal extension. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Restricted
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
open CantorMass Stem Localization
variable {φ χ₀ : BinarySchema 1}
section
variable (I₀ : kpair_convention_l.Interpretation M)

set_predicate Bound_d / bound_m (w S) in M using I₀ :=
  ⟪∃ g, Formula.satisfies_isFunctionFromTo_iff(g,w,w) ∧
    ∀ i f, entry_sat_l(i,f,S) → Values.eventually_sat_l(w,f,g)⟫

set_predicate Capture_d / capture_m (w S) in M using I₀ :=
  ⟪∃ s, Stem.slalom_sat_l(w,s,w) ∧ ∀ i f, entry_sat_l(i,f,S) → ∃ n ∈ w,
    ∀ k ∈ w, n ∈ k → ∀ a x, entry_sat_l(k,a,s) → entry_sat_l(k,x,f) → x ∈ a⟫
end

variable {N₀ : Structure.{u}} (C₀ : N₀.Models ZFC) (j₀ : M.Domain → N₀.Domain)
  (inj : Function.Injective j₀)
  (full : ∀ a y, N₀.mem y (j₀ a) ↔ ∃ x, M.mem x a ∧ j₀ x = y)
  (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal pairs w μ)
  (rows : BaireRows_d pairs w μ S) (tag : key a w μ S)
  {H₀ : N₀.Domain} (sub : N₀.MemberSubset H₀ (j₀ P))
  (gen : Generic_d M P Q P (fun p => N₀.mem (j₀ p) H₀))

include hw inf rows

theoremₛ live (ran : ∀ y, M.mem y R ↔ ∃ i, ent i y S) :
    ∃ f, M.mem f R ∧ func f w w := by
  obtain_dep ⟨o,_,ho⟩ := hw.1.1
  obtain_dep ⟨_,h⟩ := inf.2
  obtain_dep ⟨i,hi,_⟩ := h.1.2.2 o ho
  obtain_dep ⟨_,fn⟩ := rows.1
  obtain_dep ⟨f,_,ij⟩ := fn.2.2 i hi
  exact ⟨f,(ran f).mpr ⟨i,ij⟩,rows.2 i f ij⟩

include inj full tag sub gen

theoremₛ hechler_generic (res : Small.Solution_d pairs hechler w θ P o A a Q) :
    Bound_d (pairing C₀) (j₀ w) (j₀ S) := by
  obtain_dep ⟨_,_,_,_,_,_,_,ran,pos,part,pre,pr,_⟩ := solution Z tag res
  obtain_dep ⟨_,ui,gu,_⟩ := Small.image_generic Z pr C₀ j₀ inj full pre sub gen
  obtain_dep ⟨g,fg,ok⟩ := dominates Z C₀ j₀ inj full hw part ui gu (live Z hw inf rows ran) pos
  refine ⟨g,fg,?_⟩
  intro i f h
  obtain_dep ⟨k,x,kx,rfl,rfl⟩ := image_entry_pull_l kp C₀.1 j₀ inj full h
  exact ok x ((ran x).mpr ⟨k,kx⟩) (rows.2 k x kx)

theoremₛ loc_generic (res : Small.Solution_d pairs localization w θ P o A a Q) :
    Capture_d (pairing C₀) (j₀ w) (j₀ S) := by
  obtain_dep ⟨_,_,_,_,_,_,_,ran,pos,part,pre,pr,_⟩ := solution Z tag res
  obtain_dep ⟨_,ui,gu,_⟩ := Small.image_generic Z pr C₀ j₀ inj full pre sub gen
  obtain_dep ⟨g,fg,ok⟩ := captures Z C₀ j₀ inj full hw part ui gu (live Z hw inf rows ran) pos
  refine ⟨g,fg,?_⟩
  intro i f h
  obtain_dep ⟨k,x,kx,rfl,rfl⟩ := image_entry_pull_l kp C₀.1 j₀ inj full h
  exact ok x ((ran x).mpr ⟨k,kx⟩) (rows.2 k x kx)

end Guardrail.Restricted
end InfinitaryCombinatorics.CountableSupport
