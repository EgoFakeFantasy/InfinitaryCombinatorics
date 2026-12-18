import CantorPacking

/-! Finite approximation and the dyadic union estimate for open sets. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace CantorMass
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M

/-- Remove a finite level so that every remaining clopen has
prescribed small cost. A maximal disjoint family of expensive
clopens must be internally finite, by counting at a common level. -/
theoremₛ approximate (hw : M.IsOmega w) (power : pow P w)
    (hi : M.mem i w) (hk : M.mem k w) (X : M.Domain) :
    ∃ b, M.mem b w ∧ M.MemberSubset i b ∧ ∀ V, Layer_d M P X b V →
      ∀ A, Clopen_d M w P A → M.MemberSubset A X →
        (∀ x, M.mem x A → ¬ M.mem x V) → Tiny_d pairs w k A := by
  obtainₛ D,d := ⟪𝒫(k)⟫
  obtainₛ Q,qp := ⟪𝒫(P)⟫
  obtainₛ I,cut := ⟪A ∈ Q | clopen_sat_l(w,P,A) ∧ A ⊆ X ∧ ¬ tiny_sat_l(w,k,A)⟫ using pairs
  obtain_dep ⟨J,ji,sep,max⟩ := disjoint Z hw I
  have cl A (ha : M.mem A J) := ((cut A).mp (ji A ha)).2.1
  have bound : card J D := by
    refine finite_test Z hw (small_words Z hw hk d) (fun L lj fl =>
      large_family Z hw power fl (fun A ha => cl A (lj A ha))
        (fun A B x ha hb => sep A (lj A ha) B (lj B hb) x) ?_)
    exact fun A ha h => ((cut A).mp (ji A (lj A ha))).2.2.2 ⟨D,d,h⟩
  obtain_dep ⟨m,hm,dm⟩ := small_words Z hw hk d
  obtain_dep ⟨n,hn,dec⟩ := decide_family Z hw (I := J) ⟨m,hm,trans Z bound dm⟩ cl
  obtain_dep ⟨b,hb,ib,nb⟩ := join_nat Z hw hi hn
  refine ⟨b,hb,ib,?_⟩
  intro V v A ca sub out
  apply Classical.byContradiction
  intro big
  have ne : ∃ x, M.mem x A := Classical.byContradiction fun no =>
    big (tiny_empty Z hw k (fun x hx => no ⟨x,hx⟩))
  obtain_dep ⟨B,hB,x,xa,xb⟩ := max A ((cut A).mpr ⟨(qp A).mpr ca.1,ca,sub,big⟩) ne
  have bx := ((cut B).mp (ji B hB)).2.2.1
  exact out x xa ((v x).mpr ⟨ca.1 x xa,fun y hy h => bx y (dec B hB x xb y hy (trim nb h))⟩)

theorem open_union (a : Open_d M w P A) (b : Open_d M w P B)
    (un : ∀ x, M.mem x C ↔ M.mem x A ∨ M.mem x B) : Open_d M w P C := by
  refine ⟨fun x hx => ((un x).mp hx).elim (a.1 x) (b.1 x),?_⟩
  intro x hx
  rcases (un x).mp hx with xa | xb
  · obtain ⟨n,hn,h⟩ := a.2 x xa
    exact ⟨n,hn,fun y hy e => (un y).mpr (.inl (h y hy e))⟩
  obtain ⟨n,hn,h⟩ := b.2 x xb
  exact ⟨n,hn,fun y hy e => (un y).mpr (.inr (h y hy e))⟩

include Z in
theoremₛ open_diff (hw : M.IsOmega w) (a : Open_d M w P A) (b : Clopen_d M w P B)
    (diff : ∀ x, M.mem x C ↔ M.mem x A ∧ ¬ M.mem x B) : Open_d M w P C := by
  refine ⟨fun x hx => a.1 x ((diff x).mp hx).1,?_⟩
  intro x hx
  obtain ⟨xa,out⟩ := (diff x).mp hx
  obtain_dep ⟨n,hn,h⟩ := a.2 x xa
  obtain_dep ⟨m,hm,d⟩ := b.2
  obtain_dep ⟨l,hl,nl,ml⟩ := join_nat Z hw hn hm
  exact ⟨l,hl,fun y hy e => (diff y).mpr ⟨h y hy (trim nl e),
    fun yb => out (d y yb x (a.1 x xa) (flip (trim ml e)))⟩⟩

variable (M : Structure.{u}) in
set_predicate Either_d / either_m (P A B n x) in M :=
  ⟪inside_sat_l(P,A,n,x) ∨ inside_sat_l(P,B,n,x)⟫

theoremₛ light_pair (hw : M.IsOmega w) (power : pow P w) (hl : M.mem l w) (kl : M.mem k l)
    (a : Open_d M w P A) (b : Open_d M w P B)
    (ca : Light_d pairs w P l A) (cb : Light_d pairs w P l B)
    (un : ∀ x, M.mem x X → M.mem x A ∨ M.mem x B) : Light_d pairs w P k X := by
  intro C cl sub
  let ρ := (((Definable.nilEnv w).push P).push A).push B
  let φ : BinarySchema 3 := {
    code := closedₛ either_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel n x : φ.denote ρ n x ↔ Either_d M P A B n x :=
    readₛ either_sat_l M ((ρ.push n).push x)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨m,hm,bound⟩ := sweep_formula Z hw power cl φ ρ (by
    intro x hx
    rcases un x (sub x hx) with xa | xb
    · obtain_dep ⟨n,hn,h⟩ := a.2 x xa
      exact ⟨n,hn,n,hn,fun y _ xy => (rel n y).mpr (.inl (fun z hz yz => h z hz (link xy yz)))⟩
    obtain_dep ⟨n,hn,h⟩ := b.2 x xb
    exact ⟨n,hn,n,hn,fun y _ xy => (rel n y).mpr (.inr (fun z hz yz => h z hz (link xy yz)))⟩)
  obtain_dep ⟨U,u⟩ := layer Z P A m
  obtain_dep ⟨V,v⟩ := layer Z P B m
  apply pair_cost Z hw hl kl (ca U (clopen_layer hm u) (layer_sub u))
    (cb V (clopen_layer hm v) (layer_sub v))
  intro x hx
  obtain_dep ⟨n,hn,h⟩ := bound x hx
  have nm := ((hw.isOrdinal kp).mem hm).transitive.memberSubset hn
  exact ((rel n x).mp h).imp
    (fun h => (u x).mpr ⟨cl.1 x hx,fun y hy e => h y hy (trim nm e)⟩)
    (fun h => (v x).mpr ⟨cl.1 x hx,fun y hy e => h y hy (trim nm e)⟩)

end CantorMass
end InfinitaryCombinatorics.CountableSupport
