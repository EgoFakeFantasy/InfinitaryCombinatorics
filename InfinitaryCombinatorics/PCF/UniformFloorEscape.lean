import InfinitaryCombinatorics.PCF.RowWidthAlternative

/-!
# A fixed-floor mixed obstruction or coherent escape with diverging true row width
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

  {a : ℕ → ℕ} {N : ℕ} {Y : Ideal (Point δ)} {M : ℕ → Ideal (Point δ)}
  {b' : ℕ → Cardinal.{u}} {g' : ℕ → ℕ → Point δ} {A' : ℕ → Set (Point δ)}
  {F : Set (Point δ)} {β : Point δ}
  {x : ℕ → Point δ}
theorem ReceiverData.wide_failure (h : ReceiverData k μ C D B P r f)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j)
    (hc : ContinuousBelow k) (hg : StrictMono k) (he : ∀ ξ < μ, ∃ j, ξ < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hdm : DominantTrace k μ B E R) (hRE : R ⊆ E) (hED : E ⊆ D) (hR : IsClub R) :
    (∃ d, FixedFloorEdge k μ B R d) ∨
      ∃ A ⊆ R, IsClub A ∧ EscapingFloors k μ B A ∧
        ∃ T ⊆ A, IsClub T ∧ CoherentWidth k μ B A T := by
  rcases persistentFloor_or_escape hd hu hR k μ B with ⟨d,hp⟩ | ⟨A,hA,ha,hn⟩
  · exact Or.inl ⟨d,hp.fixed h hd hu hk hc hg he hw hdm hRE hED⟩
  have hdm' : DominantTrace k μ B E A :=
    fun i U τ hU hv => hdm i U τ (hU.enlarge hA) hv
  obtain ⟨T,hT,ht,_,hy⟩ := h.exact_panels hd hu hk hc hg he hw hdm' (hA.trans hRE) hED ha
  refine Or.inr ⟨A,hA,ha,hn,T,hT,ht,fun i U τ hU hv => ?_⟩
  have hnone := hn _ _ _ (hU.enlarge hT) hv
  have hl := hdm'.low_slabs (fun j => (hu.trans (hk j)).le)
    (fun j => (mk_ord_toType δ).trans_lt (hk j)) h.system (hA.trans hRE)
    (hU.enlarge hT) hv hnone
  obtain ⟨V,b,hp,_⟩ := hy i U τ hU hv
  obtain ⟨g,α,hg'⟩ := hp.escape_names hu hk hc hg he hU.ultra hv hnone
  refine ⟨V,b,g,α,hp,hg',?_,fun _ hJ _ hξ d =>
    hp.line hg' hu hk hc hg hw h.system hU hv hl hJ hξ d⟩
  obtain ⟨x,a,hline,_⟩ := hp.line (A := univ) hg' hu hk hc hg hw h.system hU hv hl
    (U.eventually_of_forall (fun j => mem_univ j)) (hu.trans (hk α)) 0
  exact hline.not_thin (fun j => (hu.trans (hk j)).le) Subset.rfl le_rfl

end InfinitaryCombinatorics.PCF
