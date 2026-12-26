import Formalizations.CHBracket.Branches

/-!
# One new old vertex (Lemma 7.1)

We make only one application of the simultaneous transfer lemma for
each early neighbourhood. The finite subcover is chosen before the old
vertex is selected.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.GraphData
open Set Filter Forcing
noncomputable section

variable {I C V Q G : Type} [LinearOrder I] {π : ℕ → I} {f : Z → Z → C}
  (K₀ : GraphData π f)

def palette : Set C := {e | e = K₀.d.1 ∨ e = K₀.d.2}

def Pass (x y : Z) : Prop :=
  ∃ a b, K₀.J a = x ∧ K₀.J b = y ∧ Match a b

def Phi (x y : Z) (e : C) : Prop :=
  x.1 ≠ y.1 ∧ (K₀.Pass x y → e ∈ K₀.palette)

theorem pass_iff (a b) : K₀.Pass (K₀.J a) (K₀.J b) ↔ Match a b := by
  refine ⟨?_,fun h => ⟨a,b,rfl,rfl,h⟩⟩
  rintro ⟨a',b',e,g,h⟩
  rwa [← K₀.emb.injective e,← K₀.emb.injective g]

theorem pass_color {x y} (h : K₀.Pass x y) : f x y ∈ K₀.palette := by
  obtain ⟨a,b,rfl,rfl,hm⟩ := h
  exact K₀.colors _ _ hm

theorem pass_local {x y} (hx : x ∈ K₀.K) (hy : y ∈ K₀.K) (ne : x.1 ≠ y.1) :
    ∃ n, ∀ u ∈ K₀.K, ∀ v ∈ K₀.K, Close n x u → Close n y v →
      u.1 ≠ v.1 ∧ (K₀.Pass u v ↔ K₀.Pass x y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  obtain ⟨n,hn⟩ := K₀.finite_comparison ne
  refine ⟨n,?_⟩
  rintro _ ⟨a',rfl⟩ _ ⟨b',rfl⟩ e g
  rw [K₀.pass_iff,K₀.pass_iff]
  exact hn _ _ e g

/-- Equation (8) concerns the actual edge colour e. -/
theorem same_graph {x y} {z : X} {e : C} (hx : (z,x) ∈ K₀.R) (hy : (z,y) ∈ K₀.R)
    (h : K₀.Phi x y e) : e ∈ K₀.palette := by
  obtain ⟨a,rfl⟩ := K₀.in_K hx
  obtain ⟨b,rfl⟩ := K₀.in_K hy
  exact h.2 ((K₀.pass_iff _ _).mpr (K₀.same_section hx hy fun eq =>
    h.1 ((K₀.emb.first a b).mpr eq)))

variable [Preorder Q] (O : Observations V Q G C) (A : ProductPartition Q C)

/-- For fixed early input x, the face either cannot match any nearby
early input, or admits a common product bound. -/
def Separated (x : Z) (n : ℕ) (r : Q) : Prop :=
  ∀ u ∈ K₀.K, Close n x u → ∀ v ∈ O.chart.possible r, u.1 ≠ v.1

def Mismatch (x : Z) (n : ℕ) (r : Q) : Prop :=
  ∀ u ∈ K₀.K, Close n x u → ∀ v ∈ O.chart.possible r, ¬ K₀.Pass u v

def Bound (x : Z) (n : ℕ) (r : Q) : Prop :=
  ∀ p, O.chart.inside p x n → cone (p,r) ≤ A.event K₀.palette

def Resolved (x : Z) (n : ℕ) (r : Q) : Prop :=
  K₀.Separated O x n r ∧ (K₀.Mismatch O x n r ∨ K₀.Bound O A x n r)

theorem resolve_mono {x n m r t} (h : K₀.Resolved O A x n r) (le : t ≤ r) (l : n ≤ m) :
    K₀.Resolved O A x m t := by
  refine ⟨fun u hu e v hv => h.1 _ hu (e.shorten l) _ (O.chart.mono le hv),?_⟩
  rcases h.2 with a|b
  · exact Or.inl fun u hu e v hv => a _ hu (e.shorten l) _ (O.chart.mono le hv)
  right
  intro p hp
  exact (cone_mono (show (p,t) ≤ (p,r) from ⟨le_rfl,le⟩)).trans
    (b _ (fun _ he => (hp _ he).shorten l))

theorem resolve_face (locality : A.Local O.chart f) {x : Z} (hx : x ∈ K₀.K)
    (q : Q) (inside : O.chart.possible q ⊆ K₀.K) :
    ∃ r ≤ q, ∃ n, K₀.Resolved O A x n r := by
  obtain ⟨y,hy,diff⟩ := O.chart.away q x.1
  obtain ⟨n,stable⟩ := K₀.pass_local hx (inside hy) diff.symm
  obtain ⟨k,rect⟩ := locality x y diff.symm
  obtain ⟨r,le,near⟩ := O.chart.locate q y hy (max n k)
  have control (u) (hu : u ∈ K₀.K) (e : Close (max n k) x u) (v) (hv : v ∈ O.chart.possible r) :=
    stable _ hu _ (inside (O.chart.mono le hv)) (e.shorten (le_max_left _ _))
      ((near _ hv).shorten (le_max_left _ _))
  refine ⟨r,le,max n k,fun u hu e v hv => (control u hu e v hv).1,?_⟩
  by_cases h : K₀.Pass x y
  · right
    intro p hp
    exact (rect p r (fun _ a => (hp _ a).shorten (le_max_right _ _))
      (fun _ a => (near _ a).shorten (le_max_right _ _))).trans (A.val_le (K₀.pass_color h))
  exact Or.inl fun u hu e v hv g => h ((control u hu e v hv).2.mp g)

theorem resolve_all (locality : A.Local O.chart f) {x : Z} (hx : x ∈ K₀.K)
    {q : Q} (inside : O.chart.possible q ⊆ K₀.K) (g : G) :
    ∃ t, O.front.rule.pure g q t ∧ ∃ n, ∀ σ, K₀.Resolved O A x n (O.front.atFace g σ t) := by
  obtain ⟨t,le,ht⟩ := O.front.decide g q (fun r => ∃ n, K₀.Resolved O A x n r)
    (by
      rintro r s l ⟨n,hn⟩
      exact ⟨n,K₀.resolve_mono O A hn l le_rfl⟩)
    (fun r l => K₀.resolve_face O A locality hx r ((O.chart.mono l).trans inside))
  choose n hn using ht
  obtain ⟨m,hm⟩ := Finite.exists_le n
  exact ⟨t,le,m,fun σ => K₀.resolve_mono O A (hn σ) le_rfl (hm σ)⟩

def Demand (i : V) (q : Q) : Prop :=
  ∀ a ∈ O.outcome i q, K₀.Phi (O.label i) a.1 a.2

theorem demand_mono {i : V} {q r : Q} (le : r ≤ q) (h : K₀.Demand O i q) :
    K₀.Demand O i r := fun _ ha => h _ (O.mono i le ha)

variable {A O} {U : Filter V}

theorem local_step (locality : A.Local O.chart f) (tr : Transfers O U A)
    {q : Q} (inside : O.chart.possible q ⊆ K₀.K) (g : G) {x : Z} (hx : x ∈ K₀.K) :
    ∃ n, ∀ᶠ i in U, O.active i → O.label i ∈ K₀.K → Close n x (O.label i) →
      ∃ r, O.front.rule.pure g q r ∧ K₀.Demand O i r := by
  obtain ⟨t,le,n,ready⟩ := K₀.resolve_all O A locality hx inside g
  let W := {σ | K₀.Bound O A x n (O.front.atFace g σ t)}
  have h := tr g t W K₀.palette x n (fun _ hσ => hσ)
  refine ⟨n,h.mono fun i hi active mem he => ?_⟩
  obtain ⟨r,rt,works⟩ := hi active he
  refine ⟨r,O.front.trans le rt,?_⟩
  intro a ha
  obtain ⟨σ,hσ⟩ := O.cover _ _ g _ ha
  have poss := O.chart.mono (O.front.keep rt σ) (O.proj _ _ _ hσ)
  refine ⟨(ready σ).1 _ mem he _ poss, fun pass => ?_⟩
  have good : σ ∈ W := (ready σ).2.resolve_left fun miss => miss _ mem he _ poss pass
  exact works _ good _ hσ

/-- One common set in the old filter works for all eligible early labels. -/
theorem add_vertex (locality : A.Local O.chart f) (tr : Transfers O U A)
    {q : Q} (inside : O.chart.possible q ⊆ K₀.K) (g : G) :
    ∀ᶠ i in U, O.active i ∧ O.label i ∈ K₀.K →
      ∃ r, O.front.rule.pure g q r ∧ K₀.Demand O i r := by
  choose n hn using fun x : K₀.K => K₀.local_step locality tr inside g x.property
  obtain ⟨s,cover⟩ := K₀.closed_K.isCompact.elim_nhds_subcover'
    (fun x hx => {y | Close (n ⟨x,hx⟩) x y}) (fun x hx => Close.nhds _ _)
  have all : ∀ᶠ i in U, ∀ x ∈ (s : Set K₀.K), O.active i → O.label i ∈ K₀.K →
      Close (n x) x.val (O.label i) → ∃ r, O.front.rule.pure g q r ∧ K₀.Demand O i r :=
    (eventually_all_finite s.finite_toSet).mpr (fun x _ => hn x)
  refine all.mono fun i h hi => ?_
  obtain ⟨x,hx,hit⟩ := mem_iUnion₂.mp (cover hi.2)
  exact h _ hx hi.1 hi.2 hit

end
end InfinitaryCombinatorics.Formalizations.CHBracket.GraphData
