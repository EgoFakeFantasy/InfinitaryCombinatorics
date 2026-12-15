import InfinitaryCombinatorics.PCF.AtlasProjection

/-!
# Either one floor realizes the value or a whole countable atlas works

At a cut of the refined club choose the finite covers and the
thresholds before quantifying over the original terminal laws.
The latter may still have different target cuts.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {g : Point δ → Point δ} {l : Point δ}

  {F : ℕ → Set (Point δ)} {Y : Set (Point δ)}
def UniformAtlas (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (R T : Set (Point δ))
    (i : Point δ) (τ : Cardinal.{u}) : Prop :=
  ∃ F, FloorAtlas k B R T i τ F ∧
    (∀ ν, OnSupport (horizontalRow k 0) (⋃ n, F n) ν →
      AtTail (horizontalRow k 0) R i ν ∧ ν ≤ τ ∧ (ν < τ → ν ∈ range (horizontalRow k 0))) ∧
    ∀ g, AtlasMap k B T i F g → ∀ U, CutLaw T i U → TerminalDefect k μ U τ →
      CountableProjection k μ i U τ g

theorem ReceiverData.uniform_atlas (h : ReceiverData k μ C D B P r f)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j)
    (hc : ContinuousBelow k) (hg : StrictMono k) (he : ∀ ξ < μ, ∃ j, ξ < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hdm : DominantTrace k μ B E R) (hRE : R ⊆ E) (hED : E ⊆ D) (hR : IsClub R) :
    ∃ T ⊆ R, IsClub T ∧ ∀ i ∈ T, ∀ τ < μ, PrefixTop k E i τ →
      (∃ j, j < i) → OnOneFloor k B R i τ ∨ UniformAtlas k μ B R T i τ := by
  obtain ⟨T,ht,hT,ha⟩ := h.reflect_subclub hd hu hk hg hc hw hR (hRE.trans hED)
  refine ⟨T,ht,hT,fun i hi τ hτ htop hlo => ?_⟩
  by_cases hx : OnOneFloor k B R i τ
  · exact Or.inl hx
  have h0 (t) := (hu.trans (hk t)).le
  have hp (t) := (mk_ord_toType δ).trans_lt (hk t)
  obtain ⟨F,hF⟩ := ha.atlas h0 hp hw h.system hi hdm hRE htop hτ hlo hx
  refine Or.inr ⟨F,hF,?_,fun g hs U hU hv =>
    hF.project hs hu hk hc hg he h.system hRE htop
      (fun t hy => hc.singular hg (h.limits t (hED (hRE hy))) hu (hk t)) hU hv⟩
  intro ν hv
  have hl := (hF.read h0 hp hRE htop hv).2
  exact ⟨hl,hdm.on_cut hRE htop hτ hl⟩

end InfinitaryCombinatorics.PCF
