import VerticalSmall

/-! Bounding the supports of decisions by two uses of directedness. -/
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

section
variable (M : Structure.{u})

/-- A possible value at n, forced in the top order but given
by a name over B. No rank bound on this name is imposed. -/
set_predicate Value_d / value_m (b D V f n p B s) in M :=
  ⟪name_sat_l(B,s) ∧ ∃ c, check_sat_l(b,n,c) ∧ rel_force_sat_l(D,V,D,f,p,c,s)⟫

set_predicate Vote_d / vote_m (Y L i b D V f n p U) in M :=
  ⟪U ∈ Y ∧ ∃ H K B R s, Cell_d(L,U,H,K) ∧ entry_sat_l(i,B,H) ∧ entry_sat_l(i,R,K) ∧
    p ∈ B ∧ Value_d(b,D,V,f,n,p,B,s)⟫

/-- Predensity is needed only on the part of the top order
where a value has some lower-row name. -/
set_predicate Reps_d / reps_m (Y L i b D V f n U) in M :=
  ⟪U ∈ Y ∧ ∀ p ∈ D, (∃ W, Vote_d(Y,L,i,b,D,V,f,n,p,W)) →
    ∃ q, Vote_d(Y,L,i,b,D,V,f,n,q,U) ∧ cmp_sat_l(D,V,D,p,q)⟫
end

theoremₛ value_mono (sub : M.MemberSubset B E) (v : Value_d M b D V f n p B s) :
    Value_d M b D V f n p E s := ⟨incl_name sub v.1,v.2⟩

variable (mat : Grid_d pairs w b δ X L) (cover : Cover_d M S X Y)
include mat

/-- The name and its deciding condition pass together to any
larger row. Neither needs to be a check name. -/
theoremₛ vote_at (v : Vote_d M Y L i b D V f n p U) (us : M.MemberSubset U W)
    (c : Cell_d M L W F G) (he : ent i E F) (hj : ent i J G) :
    M.mem p E ∧ ∃ s, Value_d M b D V f n p E s := by
  obtain_dep ⟨_,H,K,B,R,sx,lo,hb,hr,hp,h⟩ := v
  have sys := ((mat.2.2.1 W F G).mp c).2.1
  have sub := mat.2.2.2 _ _ _ _ _ _ lo c us i ((sys.conditions.2.2 i).mpr ⟨E,he⟩)
    B R E J hb hr he hj
  exact ⟨sub.1 _ hp,sx,value_mono sub.1 h⟩

include cover

theoremₛ vote_mono (v : Vote_d M Y L i b D V f n p U) (uw : M.MemberSubset U W)
    (hw : M.mem W Y) : Vote_d M Y L i b D V f n p W := by
  obtain_dep ⟨F,G,c⟩ := (mat.2.1 W (cover.2.1 W hw)).2
  have hi : M.mem i δ := by
    obtain_dep ⟨_,H,K,B,_,_,lo,hb,_⟩ := v
    exact (((mat.2.2.1 U H K).mp lo).2.1.conditions.2.2 i).mpr ⟨B,hb⟩
  have sys := ((mat.2.2.1 W F G).mp c).2.1
  obtain_dep ⟨E,he⟩ := (sys.conditions.2.2 i).mp hi
  obtain_dep ⟨J,hj⟩ := (sys.relations.2.2 i).mp hi
  obtain_dep ⟨hp,s,h⟩ := vote_at Z mat v uw c he hj
  exact ⟨hw,F,G,E,J,s,c,he,hj,hp,h⟩

theoremₛ reps_mono (h : Reps_d M Y L i b D V f n U) (uw : M.MemberSubset U W) (hw : M.mem W Y) :
    Reps_d M Y L i b D V f n W := by
  refine ⟨hw,?_⟩
  intro p hp v
  obtain_dep ⟨q,vq,cq⟩ := h.2 p hp v
  exact ⟨q,vote_mono Z mat cover vq uw hw,cq⟩

/-- First choose a maximal antichain of all available decisions.
The θ-chain condition bounds the number of rows needed for n. -/
theoremₛ reps (ot : ord θ) (dir : Directed_d pairs θ Y)
    (O : order D V D) (cc : ChainAt_d pairs θ D V)
    (i f n : M.Domain) : ∃ U, Reps_d M Y L i b D V f n U := by
  obtainₛ T,cut := ⟪p ∈ D | ∃ U, Vote_d(Y,L,i,b,D,V,f,n,p,U)⟫
  obtain_dep ⟨A,sub,ant,maximal⟩ := antichain_subset_l Z O T
  let ρ := ((((((((Definable.nilEnv b).push Y).push L).push i).push b).push D).push V).push f).push n
  let φ : BinarySchema 8 := {
    code := closedₛ vote_m (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel p U : φ.denote ρ p U ↔ Vote_d M Y L i b D V f n p U :=
    readₛ vote_sat_l M Z.1 ((ρ.push p).push U)
      (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨W,hw,upper⟩ := bound_choices Z ot dir (cc A ant) φ ρ (by
    intro p hp
    obtain_dep ⟨U,h⟩ := ((cut p).mp (sub p hp)).2
    exact ⟨U,(rel p U).mpr h⟩) (fun p U h => ((rel p U).mp h).1)
  refine ⟨W,hw,?_⟩
  intro p hp v
  obtain_dep ⟨q,hq,pq⟩ := maximal p ((cut p).mpr ⟨hp,v⟩) hp (nz Z hp)
  obtain_dep ⟨U,h,uw⟩ := upper q hq
  exact ⟨q,vote_mono Z mat cover ((rel q U).mp h) uw hw,pq⟩

/-- A second use of directedness chooses the same row for every
argument. It avoids taking a union of arbitrarily sized antichains. -/
theoremₛ common_row (ot : ord θ) (dir : Directed_d pairs θ Y)
    (O : order D V D) (cc : ChainAt_d pairs θ D V) (size : Short_d pairs θ N) (i f : M.Domain) :
    ∃ U, M.mem U Y ∧ ∀ n, M.mem n N → Reps_d M Y L i b D V f n U := by
  let ρ := (((((((Definable.nilEnv b).push Y).push L).push i).push b).push D).push V).push f
  let φ : BinarySchema 7 := {
    code := closedₛ reps_m (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel n U : φ.denote ρ n U ↔ Reps_d M Y L i b D V f n U :=
    readₛ reps_sat_l M Z.1 ((ρ.push n).push U)
      (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨W,hw,upper⟩ := bound_choices Z ot dir size φ ρ (by
    intro n _
    obtain_dep ⟨U,h⟩ := reps Z mat cover ot dir O cc i f n
    exact ⟨U,(rel n U).mpr h⟩) (fun n U h => ((rel n U).mp h).1)
  refine ⟨W,hw,?_⟩
  intro n hn
  obtain_dep ⟨U,h,uw⟩ := upper n hn
  exact reps_mono Z mat cover ((rel n U).mp h) uw hw

end Matrix
end InfinitaryCombinatorics.CountableSupport
