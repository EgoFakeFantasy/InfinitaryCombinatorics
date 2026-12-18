import HullRectangles

/-! The product bound for repeated intersections of directed pieces. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Submatrix
open Matrix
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
theoremₛ decrease (le : card ν τ) (h : Strong_d pairs τ S E) : Strong_d pairs ν S E :=
  fun B sub size => h B sub (compose_size Z size le)

/-- At each further thinning refine the cover. A piece U is
replaced by all U ∩ Hᵢ. The union of the tower itself need not
have the high directedness of any of these new pieces. -/
theoremₛ refine_pieces (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal pairs w ρ)
    (reg : M.IsRegularCardinal pairs δ) (len : card δ ρ)
    (p : Pieces_d pairs S E Y τ β) (size : card β ρ)
    (thin : Thinning_d pairs A μ θ δ J R f H) (cut : Trace_d M S H X)
    (listed : ∀ U, M.mem U Y → ent U E R)
    (lo : card ν τ) (le : card ν μ) :
    ∃ W, Pieces_d pairs X E W ν ρ := by
  obtain_dep ⟨⟨G,h⟩,ref⟩ := thin
  have sub U (hu : M.mem U Y) : M.MemberSubset U S :=
    fun x hx => (p.2.1 x).mpr ⟨U,hu,hx⟩
  obtain_dep ⟨W,sm,law⟩ := rectangles Z hw inf len (compose_size Z p.1 size) h.1 sub
  refine ⟨W,sm,fun x => ⟨?_,?_⟩,?_⟩
  · intro hx
    obtain ⟨xs,xh⟩ := (cut x).mp hx
    obtain_dep ⟨U,hu,xu⟩ := (p.2.1 x).mp xs
    obtain_dep ⟨j,hj⟩ := reg.isLimitOrdinal.2.1
    obtain_dep ⟨i,_,K,ik,xk⟩ := locate Z (rows_of Z h) h.2.2.1 hj xh
    obtain_dep ⟨B,tr⟩ := trace Z U K
    exact ⟨B,(law B).mpr ⟨U,hu,i,K,ik,tr⟩,(tr x).mpr ⟨xu,xk⟩⟩
  · rintro ⟨B,hb,xb⟩
    obtain_dep ⟨U,hu,i,K,ik,tr⟩ := (law B).mp hb
    obtain ⟨xu,xk⟩ := (tr x).mp xb
    exact (cut x).mpr ⟨sub U hu x xu,(h.2.2.1 x).mpr (.inr ⟨i,K,ik,xk⟩)⟩
  intro B hb
  obtain_dep ⟨U,hu,i,K,ik,tr⟩ := (law B).mp hb
  exact strong_trace Z (ref i K ik) (listed U hu) tr le (decrease Z lo (p.2.2 U hu))

end Submatrix
end InfinitaryCombinatorics.CountableSupport
