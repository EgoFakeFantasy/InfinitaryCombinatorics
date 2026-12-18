import GuardrailColors

/-! Cofinal Δ-systems with agreement on all root colors. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail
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
theoremₛ on_root (sub : M.MemberSubset U A)
    (shared : ∀ i, M.mem i U → ∀ x, M.mem x R → ent i x T)
    (colors : Colored_d M I X A T Q) (hi : M.mem i U) :
    ∃ f, func f R X ∧ OnRoot_d M R Q i f := by
  let ρ := ((Definable.nilEnv Q).push Q).push i
  let φ : BinarySchema 2 := {
    code := closedₛ allows_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel x y : φ.denote ρ x y ↔ Allows_d M Q i x y :=
    readₛ allows_sat_l M Z.1 ((ρ.push x).push y)
      (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨f,fn,pick⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := R) (Y := X) (by
    intro x hx
    obtain_dep ⟨y,hy,ok⟩ := (colors i (sub i hi) x (shared i hi x hx)).2
    exact ⟨y,hy,(rel x y).mpr ok⟩)
  refine ⟨f,fn,fun x hx => ?_⟩
  obtain_dep ⟨y,_,xy⟩ := fn.2.2 x hx
  exact ⟨y,xy,(rel x y).mp (pick x y xy)⟩

/-- Thin once for the supports, then for one simultaneous choice
of colors at every coordinate in the root. -/
theoremₛ thin (hw : M.IsOmega w) (reg : M.IsRegularCardinal pairs κ)
    (big : M.mem w κ) (inf : M.IsInfiniteCardinal pairs w μ) (lt : M.mem μ κ) (sx : card X μ)
    (co : Often_d M κ A) (rows : FiniteRows_d pairs w A T) (colors : Colored_d M I X A T Q) :
    ∃ B R f, Delta_d pairs w κ A T B R ∧ func f R X ∧ ∀ i, M.mem i B → OnRoot_d M R Q i f := by
  obtain_dep ⟨U,R,sub,cu,fr,shared,sep⟩ := delta Z hw reg big co rows
  obtainₛ F,space := ⟪R ⟶ X⟫ using pairs
  have smallF := root_palette Z hw inf fr sx space
  obtainₛ S,un := ⟪U ∪ F⟫
  obtainₛ W,_rel,law := ⟪i, f ∈ S | OnRoot_d(R,Q,i,f)⟫ using pairs
  obtain_dep ⟨f,B,hf,hb,read⟩ := pigeonhole Z reg lt smallF cu (T := W) (by
    intro i hi
    obtain_dep ⟨f,fn,ok⟩ := on_root Z sub shared colors hi
    have h := (space f).mpr fn
    exact ⟨f,h,(law i f).mpr ⟨(un i).mpr (.inl hi),(un f).mpr (.inr h),ok⟩⟩)
  have bu : M.MemberSubset B U := fun i hi => (read i hi).1
  exact ⟨B,R,f,⟨fun i hi => sub i (bu i hi),hb,fr,fun i hi => shared i (bu i hi),
    fun i hi j hj => sep i (bu i hi) j (bu j hj)⟩,(space f).mp hf,
    fun i hi => ((law i f).mp (read i hi).2).2.2⟩

end Guardrail
end InfinitaryCombinatorics.CountableSupport
