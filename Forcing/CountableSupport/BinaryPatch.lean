import BinaryCone

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace BinaryTree
open YesMetaZFC.SetTheory.Descriptive
variable {ω B S A T p q r s t x y u v a n m k i j : M.Domain}
local_alias "sp" => Fseq_space_d pairs ω B S
local_alias "perf" => Perfect_d pairs ω B S

open Miller
variable {b : Bool}
local_alias "ord" => Order pairs ω B S A T b

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Keeps_d / keeps_m (n p q) in M using I :=
  ⟪q ⊆ p ∧ ∀ t ∈ p, Formula.satisfies_isSequenceOfLength_iff(t,n) → t ∈ q⟫

variable (M : Structure.{u}) in
set_predicate Above_d / above_m (s q r) in M :=
  ⟪∀ t ∈ q, s ⊆ t → t ∈ r⟫

theoremₛ below_level (hw : M.IsOmega ω) (h : perf p) (g : perf q)
    (keep : Keeps_d pairs n p q) (hn : M.mem n ω)
    (ht : M.mem t p) (lt : M.IsSequenceOfLength pairs t m) (mn : M.MemberSubset m n) :
    M.mem t q := by
  obtain_dep ⟨v,hv,len,comp⟩ := through Z hw h ht hn
  have tree := h.2.2.1
  exact g.2.2.1.2 v (keep.2 v hv len) t (tree.1 t ht)
    (initial Z hw h.2.1 (tree.1 t ht) (tree.1 v hv) lt len mn comp)

/-- For Sacks conditions replace just the cone through s.
Other nodes on that level keep all their descendants. -/
theoremₛ patch (hw : M.IsOmega ω) (h : perf p) (g : perf r)
    (hs : M.mem s r) (ls : M.IsSequenceOfLength pairs s n) (rp : M.MemberSubset r p) :
    ∃ q, perf q ∧ Keeps_d pairs n p q ∧ Above_d M s q r := by
  obtainₛ q,law := ⟪x ∈ p | s ⊆ x → x ∈ r⟫
  have tree := h.2.2.1
  have sub : M.MemberSubset q p := fun x hx => ((law x).mp hx).1
  have inc : M.MemberSubset r q := fun x hx => (law x).mpr ⟨rp x hx,fun _ => hx⟩
  obtain_dep ⟨o,ho,empty⟩ := g.2.2.2.1
  have perfect : perf q := by
    refine ⟨h.1,h.2.1,⟨go sub tree.1,?_⟩,⟨o,inc o ho,empty⟩,?_⟩
    · intro x hx y ys yx
      refine (law y).mpr ⟨tree.2 x (sub x hx) y ys yx,?_⟩
      intro sy
      exact g.2.2.1.2 x (((law x).mp hx).2 (go sy yx)) y ys yx
    intro x hx
    by_cases xr : M.mem x r
    · obtain_dep ⟨u,hu,xu,split⟩ := g.2.2.2.2 x xr
      refine ⟨u,inc u hu,xu,?_⟩
      intro a ha
      obtain_dep ⟨v,hv,e⟩ := split a ha
      exact ⟨v,inc v hv,e⟩
    have xp := sub x hx
    have above {y} (hy : M.mem y p) (xy : M.MemberSubset x y) : M.mem y q := by
      refine (law y).mpr ⟨hy,fun sy => ?_⟩
      rcases comparable Z hw h.2.1 (tree.1 x xp) (tree.1 s (rp s hs)) (tree.1 y hy) xy sy with xs | sx
      · exact (xr (g.2.2.1.2 s hs x (tree.1 x xp) xs)).elim
      exact (xr (((law x).mp hx).2 sx)).elim
    obtain_dep ⟨u,hu,xu,split⟩ := h.2.2.2.2 x xp
    refine ⟨u,above hu xu,xu,?_⟩
    intro a ha
    obtain_dep ⟨v,hv,e⟩ := split a ha
    exact ⟨v,above hv (go xu (Fseq_end_d.subset_l pairs e)),e⟩
  refine ⟨q,perfect,⟨sub,?_⟩,fun t ht => ((law t).mp ht).2⟩
  intro x hx lx
  exact (law x).mpr ⟨hx,fun sx =>
    same_height Z hw h.2.1 (tree.1 s (rp s hs)) (tree.1 x hx) ls lx sx ▸ hs⟩

variable (M : Structure.{u}) in
set_predicate Tail_d / tail_m (n r x) in M :=
  ⟪∀ i a, entry_sat_l(i,a,x) → i ∉ n → ∃ u ∈ r, entry_sat_l(i,a,u)⟫

/-- Splice the initial word x and the tail of v, copying only digits
that occur in p. This gives a legal extension even off the selected cone. -/
theoremₛ splice (hw : M.IsOmega ω) (h : perf p) (un : Uniform_d pairs ω B p)
    (rx : Tail_d M n r x) (hx : M.mem x p) (lx : M.IsSequenceOfLength pairs x k)
    (hv : M.mem v r) (vp : M.mem v p) (lv : M.IsSequenceOfLength pairs v m)
    (km : M.MemberSubset k m) :
    ∃ y, M.mem y p ∧ M.IsSequenceOfLength pairs y m ∧ M.MemberSubset x y ∧ Tail_d M n r y := by
  have fx := (at_length Z hw h.2.1 (h.2.2.1.1 x hx) lx).2
  obtain ⟨hm,fv⟩ := at_length Z hw h.2.1 (h.2.2.1.1 v vp) lv
  obtainₛ y,fy,law := ⟪i ∈ m ↦ a ∈ B | (i ∈ k ∧ entry_sat_l(i,a,x)) ∨
    (i ∉ k ∧ entry_sat_l(i,a,v))⟫ using pairs
  case total =>
    intro i hi
    by_cases ik : M.mem i k
    · obtain_dep ⟨a,_,ia⟩ := fx.2.2 i ik
      exact ⟨a,.inl ⟨ik,ia⟩⟩
    obtain_dep ⟨a,_,ia⟩ := fv.2.2 i hi
    exact ⟨a,.inr ⟨ik,ia⟩⟩
  case unique =>
    rintro i _ a b (⟨ik,ia⟩|⟨ik,ia⟩) (⟨jk,ib⟩|⟨jk,ib⟩)
    · exact fx.1.2 i a b ia ib
    · exact (jk ik).elim
    · exact (ik jk).elim
    exact fv.1.2 i a b ia ib
  case bound =>
    rintro i a _ (⟨_,ia⟩|⟨_,ia⟩)
    · exact fx.output_mem_of_pairMember ia
    exact fv.output_mem_of_pairMember ia
  have ys := (h.2.1 y).mpr ⟨m,hm,fy⟩
  refine ⟨y,from_digits Z hw h un ys ?_,length Z hw hm fy,?_,?_⟩
  · intro i a ia
    rcases ((law i a).mp ia).2 with ⟨_,old⟩|⟨_,new'⟩
    · exact ⟨x,hx,old⟩
    exact ⟨v,vp,new'⟩
  · apply (ds_restrict_iff_l pairs fx fy.1).mp
    refine ⟨fx.1.1,?_⟩
    intro i a
    constructor
    · intro ia
      have ik := fx.input_mem_of_pairMember ia
      exact ⟨ik,(law i a).mpr ⟨km i ik,.inl ⟨ik,ia⟩⟩⟩
    rintro ⟨ik,ia⟩
    exact (((law i a).mp ia).2.resolve_right (fun e => e.1 ik)).2
  intro i a ia high
  rcases ((law i a).mp ia).2 with ⟨_,old⟩|⟨_,new'⟩
  · exact rx i a old high
  exact ⟨v,hv,new'⟩

end BinaryTree
end InfinitaryCombinatorics.CountableSupport
