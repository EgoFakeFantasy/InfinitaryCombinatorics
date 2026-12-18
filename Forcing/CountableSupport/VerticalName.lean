import VerticalVotes

/-! Collecting arbitrary lower-row values and making a uniform graph name. -/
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

/-- The pair itself is made with the *smaller* carrier B.
A pair name formed with all coefficients in D need not be a B-name. -/
set_predicate Tag_d / tag_m (b D V f B n p u) in M :=
  ⟪∃ s c, name_sat_l(B,s) ∧ check_sat_l(b,n,c) ∧ rel_force_sat_l(D,V,D,f,p,c,s) ∧
    nkpair_sat_l(B,c,s,u)⟫

set_predicate CollectTag_d / collectTag_m (b D V f B x u) in M :=
  ⟪∃ n p, kpair_sat_l(x,n,p) ∧ Tag_d(b,D,V,f,B,n,p,u)⟫

set_predicate Tagged_d / tagged_m (b D V f B N u p) in M :=
  ⟪∃ n ∈ N, Tag_d(b,D,V,f,B,n,p,u)⟫

set_predicate Copy_d / copy_m (b D V f B N r) in M :=
  ⟪name_sat_l(B,r) ∧
    (∀ u p, entry_sat_l(u,p,r) → p ∈ B ∧ Tagged_d(b,D,V,f,B,N,u,p)) ∧
    ∀ n ∈ N, ∀ p ∈ B, (∃ s, Value_d(b,D,V,f,n,p,B,s)) →
      ∃ u, entry_sat_l(u,p,r) ∧ Tag_d(b,D,V,f,B,n,p,u)⟫
end

include Z in
/-- Collection suffices for a set of potential pair names.
No selection from a proper class of lower-row names is used. -/
theoremₛ collect_tags (b D V f B N : M.Domain) :
    ∃ H, ∀ n, M.mem n N → ∀ p, M.mem p B → (∃ s, Value_d M b D V f n p B s) →
      ∃ u, M.mem u H ∧ Tag_d M b D V f B n p u := by
  obtainₛ P,prod := ⟪N × B⟫ using pairs
  obtainₛ X,cut := ⟪x ∈ P | ∃ u, CollectTag_d(b,D,V,f,B,x,u)⟫
  let ρ := (((((Definable.nilEnv b).push b).push D).push V).push f).push B
  let φ : BinarySchema 5 := {
    code := closedₛ collectTag_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel x u : φ.denote ρ x u ↔ CollectTag_d M b D V f B x u :=
    readₛ collectTag_sat_l M Z.1 ((ρ.push x).push u)
      (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨H,cover⟩ := ZF.collection_exists_d zf φ ρ X (by
    intro x hx
    obtain_dep ⟨u,h⟩ := ((cut x).mp hx).2
    exact ⟨u,(rel x u).mpr h⟩)
  refine ⟨H,?_⟩
  rintro n hn p hp ⟨s,ns,c,cc,forced⟩
  obtain_dep ⟨u,pair⟩ := nkpair_l M zf B c s
  obtain_dep ⟨x,key⟩ := pairs.total n p
  have hx := (cut x).mpr ⟨(prod x).mpr ⟨n,hn,p,hp,key⟩,u,n,p,key,s,c,ns,cc,forced,pair⟩
  obtain_dep ⟨v,hv,data⟩ := cover x hx
  obtain_dep ⟨m,q,tag,ok⟩ := (rel x v).mp data
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M key tag
  exact ⟨v,hv,ok⟩

include Z in
/-- Build a single name before choosing any generic. Collection
can include extra names, so we separate on the actual forcing test. -/
theoremₛ copy (hb : M.mem b B) (D V f N : M.Domain) : ∃ r, Copy_d M b D V f B N r := by
  obtain_dep ⟨H,cap⟩ := collect_tags Z b D V f B N
  let ρ := ((((((Definable.nilEnv b).push b).push D).push V).push f).push B).push N
  let φ : BinarySchema 6 := {
    code := closedₛ tagged_m (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel u p : φ.denote ρ u p ↔ Tagged_d M b D V f B N u p :=
    readₛ tagged_sat_l M Z.1 ((ρ.push u).push p)
      (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨r,graph,edge⟩ := name_rows_l M kp (ZF.separates_l zf) φ ρ B H
  refine ⟨r,(name_unfold_l M (name_ops_l M zf) B r).mpr ?_,?_,?_⟩
  · intro z hz
    obtain_dep ⟨u,p,_,hp,key,h⟩ := (graph z).mp hz
    obtain_dep ⟨n,_,s,c,ns,cc,_,pair⟩ := (rel u p).mp h
    exact ⟨u,p,key,hp,nkpair_name_l M zf (check_name_l M (check_range_l M zf) hb cc) ns pair⟩
  · intro u p up
    obtain ⟨_,hp,h⟩ := (edge u p).mp up
    exact ⟨hp,(rel u p).mp h⟩
  intro n hn p hp decision
  obtain_dep ⟨u,hu,tag⟩ := cap n hn p hp decision
  exact ⟨u,(edge u p).mpr ⟨hu,hp,(rel u p).mpr ⟨n,hn,tag⟩⟩,tag⟩

end Matrix
end InfinitaryCombinatorics.CountableSupport
