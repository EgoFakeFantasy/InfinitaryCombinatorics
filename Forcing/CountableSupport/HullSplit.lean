import HullRetain

/-! Splitting the directedness and cofinality bounds by repeated intersections. -/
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
/-- Each of the early towers preserves directedness at the
target lower bound and splits a cover into at most ρ pieces.
The chosen round turns the pieces into a cofinal family.
All later rounds keep such a family. -/
theoremₛ pass_pieces (first : List (Level Z w ν)) (t : Level Z w ν)
    {last : List (Level Z w ν)} (inf : M.IsInfiniteCardinal pairs w ρ)
    (pre : Preord_d M S E) (dir : Cones.Directed_d pairs S E t.length)
    (p : Pieces_d pairs S E Y t.size ρ)
    (width : card t.length t.width) (size : card ρ t.size) (len : card t.length ρ)
    (before : ∀ u, u ∈ first → M.MemberSubset t.length u.length ∧ card u.length ρ ∧
      card t.size u.width)
    (after : ∀ u, u ∈ last → card ρ u.size) :
    Across Z (first ++ t :: last) (AtIndex Z S E t.length ρ) := by
  have reg := Level.regular Z t
  induction first generalizing S Y with
  | nil =>
    change Across Z (t :: last) _
    rw [Across]
    have d := keep_directed Z t dir reg.1.1 (fun _ h => h) width
    have c := shrink_cover Z t inf p size len
    apply Ensures.map Z (Ensures.and Z d c)
    intro H ok
    obtain_dep ⟨X,tr⟩ := trace Z S H
    have idx : Cones.Index_d pairs X E t.length ρ := ⟨ok.1 X tr,ok.2 X tr⟩
    apply Across.map Z (preserve_index Z (pre_trace pre tr) idx after)
    exact fun _ h => Reaches.prepend tr h
  | cons u first ih =>
    rw [List.cons_append,Across]
    obtain ⟨lo,up,wide⟩ := before u List.mem_cons_self
    have us := Level.infinite Z u
    have le := ZF.exists_inclusionInjection zf pairs
      (us.1.1.transitive.memberSubset (Level.width_lt Z u))
    have d := keep_directed Z u dir reg.1.1 lo
      (compose_size Z (Level.length_le Z t) wide)
    have c := maintain_cover Z u inf p
      (compose_size Z size (compose_size Z wide le)) up wide
    apply Ensures.map Z (Ensures.and Z d c)
    intro H ok
    obtain_dep ⟨X,tr⟩ := trace Z S H
    obtain_dep ⟨W,p'⟩ := ok.2 X tr
    apply Across.map Z (ih (pre_trace pre tr) (ok.1 X tr) p'
      (fun a ha => before a (List.mem_cons_of_mem u ha)))
    exact fun _ h => Reaches.prepend tr h

/-- One large directed order suffices. The covering family
for the remaining rounds is produced by the proof. -/
theoremₛ split_index (first : List (Level Z w ν)) (t : Level Z w ν)
    {last : List (Level Z w ν)} (inf : M.IsInfiniteCardinal pairs w ρ)
    (pre : Preord_d M S E) (strong : Strong_d pairs t.size S E)
    (width : card t.length t.width) (size : card ρ t.size) (len : card t.length ρ)
    (before : ∀ u, u ∈ first → M.MemberSubset t.length u.length ∧ card u.length ρ ∧
      card t.size u.width)
    (after : ∀ u, u ∈ last → card ρ u.size) :
    Across Z (first ++ t :: last) (AtIndex Z S E t.length ρ) := by
  obtain_dep ⟨Y,p⟩ := one_piece Z (Level.omega Z t) inf strong
  have dir : Cones.Directed_d pairs S E t.length := by
    intro α ha
    exact decrease Z (subset_size Z ((Level.regular Z t).1.1.transitive.memberSubset ha)
      (Level.length_le Z t)) strong
  exact pass_pieces Z first t inf pre dir p width size len before after

end Submatrix
end InfinitaryCombinatorics.CountableSupport
