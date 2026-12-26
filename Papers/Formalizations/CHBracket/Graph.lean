import Formalizations.CHBracket.Limits
import Formalizations.CHBracket.Tests

/-!
# A closed family of graphs on an iterated perfect set (Lemma 6.2)

The test-dependent perfect sets and the graph family are obtained
from the same embedding. The finite comparison is locally constant on
pairs with distinct first coordinates, including in the negative case.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket
open Set Filter Topology Forcing
noncomputable section

def Close (n : ℕ) (a b : Z) : Prop := Agree n a.1 b.1 ∧ Agree n a.2 b.2

namespace Close
variable {n m : ℕ} {a b c : Z}

theorem refl (n : ℕ) (a : Z) : Close n a a := ⟨.refl _ _,.refl _ _⟩
theorem symm (e : Close n a b) : Close n b a := ⟨e.1.symm,e.2.symm⟩
theorem trans (e : Close n a b) (h : Close n b c) : Close n a c :=
  ⟨e.1.trans h.1,e.2.trans h.2⟩
theorem shorten (e : Close n a b) (l : m ≤ n) : Close m a b :=
  ⟨e.1.shorten l,e.2.shorten l⟩

theorem nhds (a : Z) (n : ℕ) : ∀ᶠ b in 𝓝 a, Close n a b :=
  ((continuous_fst.tendsto a).eventually (Agree.nhds a.1 n)).and
    ((continuous_snd.tendsto a).eventually (Agree.nhds a.2 n))

theorem inside {s : Set Z} (h : s ∈ 𝓝 a) : ∃ m, ∀ b, Close m a b → b ∈ s := by
  obtain ⟨U,hU,V,hV,sub⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨u,hu⟩ := Agree.inside hU
  obtain ⟨v,hv⟩ := Agree.inside hV
  exact ⟨max u v,fun _ e => sub ⟨hu _ (e.1.shorten (le_max_left _ _)),
    hv _ (e.2.shorten (le_max_right _ _))⟩⟩

theorem inverse {J : Z → Z} (emb : IsEmbedding J) (a : Z) (n : ℕ) :
    ∃ m, ∀ b, Close m (J a) (J b) → Close n a b := by
  have h : {b | Close n a b} ∈ 𝓝 a := nhds a n
  rw [emb.isInducing.nhds_eq_comap] at h
  obtain ⟨s,hs,sub⟩ := mem_comap.mp h
  obtain ⟨m,hm⟩ := inside hs
  exact ⟨m,fun b e => sub (hm _ e)⟩

theorem forward {J : Z → Z} (hc : Continuous J) (a : Z) (n : ℕ) :
    ∃ m, ∀ b, Close m a b → Close n (J a) (J b) :=
  inside ((hc.tendsto a).eventually (nhds (J a) n))

end Close

theorem match_iff_at {a b : Z} {n : ℕ} (e : Agree n a.1 b.1) (d : a.1 n ≠ b.1 n) :
    Match a b ↔ Agree n a.2 b.2 := by
  refine ⟨?_,fun h => ⟨n,e,d,h⟩⟩
  rintro ⟨m,h,ne,v⟩
  exact v.shorten (le_of_not_gt fun l => ne (e _ l))

theorem match_local {a b : Z} (ne : a.1 ≠ b.1) :
    ∃ n, ∀ a' b', Close n a a' → Close n b b' →
      a'.1 ≠ b'.1 ∧ (Match a' b' ↔ Match a b) := by
  obtain ⟨n,h,d⟩ := Agree.split ne
  refine ⟨n+1,fun a' b' ha hb => ?_⟩
  have aa := ha.shorten (Nat.le_succ n)
  have bb := hb.shorten (Nat.le_succ n)
  have e := aa.1.symm.trans (h.trans bb.1)
  have diff : a'.1 n ≠ b'.1 n := fun he =>
    d ((ha.1 _ (Nat.lt_succ_self n)).trans (he.trans (hb.1 _ (Nat.lt_succ_self n)).symm))
  refine ⟨fun he => diff (congrFun he n),?_⟩
  rw [match_iff_at e diff,match_iff_at h d]
  exact ⟨fun v => aa.2.trans (v.trans bb.2.symm),fun v => aa.2.symm.trans (v.trans bb.2)⟩

/-- All possible test results have a perfect fibre in the given Sacks condition. -/
def PerfectFibers (V : Tests) (T : Sacks.Poset) : Prop :=
  ∀ w : X, ∃ S : Sacks.Poset, S ≤ T ∧ ∀ z ∈ S.val, answers V z = w

variable {I C : Type} [LinearOrder I] {π : ℕ → I} {f : Z → Z → C}

structure GraphData (π : ℕ → I) (f : Z → Z → C) where
  J : Z → Z
  d : C × C
  emb : Iterated π J
  colors : ∀ a b, Match a b → f (J a) (J b) = d.1 ∨ f (J a) (J b) = d.2
  layout : Layout π

theorem closed_graph_family [WellFoundedLT I] [Countable I] [Finite C]
    (fair : Fair π) (read : Reads f) : Nonempty (GraphData π f) := by
  obtain ⟨J,d,emb,colors⟩ := FusionTree.two_colors fair read
  exact ⟨⟨J,d,emb,colors,(layout_exists fair).some⟩⟩

namespace GraphData
variable (G : GraphData π f)

def K := range G.J
def slice (V : Tests) := G.J ∘ G.layout.code V
def KV (V : Tests) := range (G.slice V)
def R : Set (X × Z) :=
  range (fun p : X × X => (p.1,G.J (p.2,G.layout.history p.1 p.2)))

theorem closed_K : IsClosed G.K := (isCompact_range G.emb.cont).isClosed

theorem slice_iterated (V : Tests) : Iterated π (G.slice V) :=
  G.emb.comp (G.layout.code_iterated V)

theorem closed_KV (V : Tests) : IsClosed (G.KV V) :=
  (isCompact_range (G.slice_iterated V).cont).isClosed

theorem KV_sub (V : Tests) : G.KV V ⊆ G.K := range_comp_subset_range _ _

theorem closed_R : IsClosed G.R := by
  have hc : Continuous (fun p : X × X => (p.1,G.J (p.2,G.layout.history p.1 p.2))) :=
    continuous_fst.prodMk (G.emb.cont.comp (continuous_snd.prodMk G.layout.history_cont))
  exact (isCompact_range hc).isClosed

theorem mem_R {z : X} {x : Z} :
    (z,x) ∈ G.R ↔ ∃ u, G.J (u,G.layout.history z u) = x := by
  constructor
  · rintro ⟨⟨z',u⟩,h⟩
    obtain ⟨rfl,e⟩ := Prod.mk.inj h
    exact ⟨u,e⟩
  rintro ⟨u,rfl⟩
  exact ⟨(z,u),rfl⟩

theorem mem_R_code {z : X} {a : Z} :
    (z,G.J a) ∈ G.R ↔ G.layout.history z a.1 = a.2 := by
  rw [G.mem_R]
  constructor
  · rintro ⟨u,hu⟩
    have e := G.emb.injective hu
    rw [← e]
  intro eq
  exact ⟨a.1,congrArg G.J (Prod.ext rfl eq)⟩

theorem in_K {z : X} {x : Z} (h : (z,x) ∈ G.R) : x ∈ G.K := by
  obtain ⟨u,rfl⟩ := G.mem_R.mp h
  exact mem_range_self _

theorem graph {z : X} {x y : Z} (hx : (z,x) ∈ G.R) (hy : (z,y) ∈ G.R)
    (e : x.1 = y.1) : x = y := by
  obtain ⟨u,rfl⟩ := G.mem_R.mp hx
  obtain ⟨v,rfl⟩ := G.mem_R.mp hy
  have eq : u = v := (G.emb.first _ _).mp e
  rw [eq]

theorem same_section {z : X} {a b : Z} (ha : (z,G.J a) ∈ G.R) (hb : (z,G.J b) ∈ G.R)
    (e : a.1 ≠ b.1) : Match a b := by
  obtain ⟨n,hn,ne⟩ := Agree.split e
  refine ⟨n,hn,ne,?_⟩
  rw [← G.mem_R_code.mp ha,← G.mem_R_code.mp hb]
  exact G.layout.history_agree hn z

theorem section_colors {z : X} {x y : Z} (hx : (z,x) ∈ G.R) (hy : (z,y) ∈ G.R)
    (ne : x ≠ y) : f x y = G.d.1 ∨ f x y = G.d.2 := by
  obtain ⟨a,rfl⟩ := G.in_K hx
  obtain ⟨b,rfl⟩ := G.in_K hy
  exact G.colors a b (G.same_section hx hy fun e => ne (G.graph hx hy ((G.emb.first _ _).mpr e)))

theorem perfect_section {V : Tests} {T : Sacks.Poset} (h : PerfectFibers V T)
    {x : Z} (hx : x ∈ G.KV V) :
    ∃ S : Sacks.Poset, S ≤ T ∧ ∀ z ∈ S.val, (z,x) ∈ G.R := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨S,le,ha⟩ := h a.2
  exact ⟨S,le,fun z hz => G.mem_R_code.mpr (G.layout.code_history (ha z hz))⟩

/-- Part (3). The comparison on image points has a finite neighbourhood
test in their actual output bits, with no membership assumption on limits
other than being in the image of the embedding. -/
theorem finite_comparison {a b : Z} (ne : (G.J a).1 ≠ (G.J b).1) :
    ∃ n, ∀ a' b', Close n (G.J a) (G.J a') → Close n (G.J b) (G.J b') →
      (G.J a').1 ≠ (G.J b').1 ∧ (Match a' b' ↔ Match a b) := by
  have emb := (G.emb.cont.isClosedEmbedding G.emb.injective).isEmbedding
  obtain ⟨m,hm⟩ := match_local (a := a) (b := b) (fun e => ne ((G.emb.first _ _).mpr e))
  obtain ⟨u,hu⟩ := Close.inverse emb a m
  obtain ⟨v,hv⟩ := Close.inverse emb b m
  refine ⟨max u v,fun a' b' ha hb => ?_⟩
  obtain ⟨diff,iff⟩ := hm _ _ (hu _ (ha.shorten (le_max_left _ _)))
    (hv _ (hb.shorten (le_max_right _ _)))
  exact ⟨fun he => diff ((G.emb.first _ _).mp he),iff⟩

end GraphData
end
end InfinitaryCombinatorics.Formalizations.CHBracket
