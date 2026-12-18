import EDLaw

/-! Transport the invariant to the intermediate model and recover uniform forcing over the actual prefix of an installed stage. -/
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
variable {K₀ : Structure.{u}} (C₀ : K₀.Models ZFC) (j₀ : M.Domain → K₀.Domain)
    (inj : Function.Injective j₀)
    (full : ∀ a y, K₀.mem y (j₀ a) ↔ ∃ x, M.mem x a ∧ j₀ x = y)
include Z C₀ inj full


theoremₛ image_kit (hw : M.IsOmega w) (hn : K₀.IsOmega (j₀ w))
    (kit : Kit_d pairs w γ μ θ P o Y A H W) :
    Kit_d (pairing C₀) (j₀ w) (j₀ γ) (j₀ μ) (j₀ θ) (j₀ P) (j₀ o)
      (j₀ Y) (j₀ A) (j₀ H) (j₀ W) := by
  obtain_dep ⟨ps,pa,ho,⟨b,empty,tag⟩,T,R,idx,reads⟩ := kit
  refine ⟨image_stock Z C₀ j₀ inj full hw hn ps,image_paint Z C₀ j₀ inj full pa,
    (image_member_l j₀ inj full).mpr ho,⟨j₀ b,?_,image_key j₀ full tag⟩,
    j₀ T,j₀ R,image_indices Z C₀ j₀ inj full idx,image_reads Z C₀ j₀ inj full reads⟩
  intro y hy
  obtain_dep ⟨x,hx,_⟩ := (full b y).mp hy
  exact empty x hx

omit C₀ inj full in
theoremₛ installed_name {m₀} {φ : UnarySchema m₀} {ρ₀ : Env M m₀}
    (hw : M.IsOmega w) (ps : Plan_d M S)
    (seq : M.IsSequenceOfLength pairs S i) (term : Terminal_d pairs w b S i D V)
    (step : Install_d pairs w b t P H B S x) (tag : key x R N t)
    (names : ∀ j, Name_d M D (ρ₀.bound j)) (free : ∀ j, Name_d M D (ρ₀.free j))
    (top' : Forces_d M D V D φ.code.erase (ρ₀.push N) b) :
    Name_d M D N ∧ ∀ p, M.mem p D → p ≠ D → Forces_d M D V D φ.code.erase (ρ₀.push N) p := by
  obtain_dep ⟨l,U,J,R',N',seq',term',tag',_,named,_⟩ := step
  obtain ⟨rfl,rfl,_⟩ := triple_unique tag tag'
  have eq := Z.1.eq_of_same_members i l fun s => (seq.2.2 s).trans (seq'.2.2 s).symm
  subst l
  obtain ⟨rfl,rfl⟩ := terminal_unique Z hw ps term term'
  obtain_dep ⟨j,F,G,_,it,hd,hv⟩ := term
  have row := it.1.stages i D V hd hv
  refine ⟨named.2.1,?_⟩
  have terms : ∀ l : Term (m₀ + 1), Name_d M D (l.eval (ρ₀.push N)) := by
    intro l
    cases l with
    | free j => exact free j
    | bound j => exact Fin.cases named.2.1 names j
  exact fun p hp ne => (forces_regular_l row.order zf φ.code.erase (ρ₀.push N) terms).1 b p
    row.base ⟨hp,ne,row.top p hp⟩ top'

end Guardrail.Eventual
end InfinitaryCombinatorics.CountableSupport
