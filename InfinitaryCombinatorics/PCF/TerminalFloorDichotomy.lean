import InfinitaryCombinatorics.PCF.FixedFloorEdge

/-!
# Persistent fixed-floor slabs or unavoidable escape on all bounded floors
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

  {F G : ℕ → Set (Point δ)} {y z : Point δ → ℕ → Point δ} {Z L : Set ℕ}
  {H : Ideal (Point δ × ℕ)} {W : Point δ × ℕ → Ideal (Point δ)} {c : Point δ × ℕ → Cardinal.{u}}
  {L' : Set (Point δ × ℕ)} {b' : Point δ × ℕ → Cardinal.{u}} {N : ℕ}
def EscapingEdges (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (R : Set (Point δ)) : Prop :=
  ∃ T ⊆ R, IsClub T ∧ EscapingFloors k μ B T ∧
    ∃ Y ⊆ T, IsClub Y ∧ ∀ i ∈ Y, ∀ U τ, CutLaw Y i U → TerminalDefect k μ U τ →
      AllSlabsLow k B T i τ ∧ ∀ q, FloorSchedule q → ∃ G l Z,
        GuardedEdge k B T i τ q G l Z ∧
        ∀ d, ∃ a, ∀ n ≥ a, ∃ s ∈ G n, ¬ TailAddress k (terminalFloor k B T d) i n s

theorem ReceiverData.floor_dichotomy (h : ReceiverData k μ C D B P r f)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j)
    (hc : ContinuousBelow k) (hg : StrictMono k) (he : ∀ ξ < μ, ∃ j, ξ < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hdm : DominantTrace k μ B E R) (hRE : R ⊆ E) (hED : E ⊆ D) (hR : IsClub R) :
    (∃ d, FixedFloorEdge k μ B R d) ∨ EscapingEdges k μ B R := by
  rcases persistentFloor_or_escape hd hu hR k μ B with ⟨d,hp⟩ | ⟨T,hT,ht,hn⟩
  · exact Or.inl ⟨d,hp.fixed h hd hu hk hc hg he hw hdm hRE hED⟩
  have hdm' : DominantTrace k μ B E T :=
    fun i U τ hU hv => hdm i U τ (hU.enlarge hT) hv
  obtain ⟨Y,hY,hy,ha⟩ := h.guarded_edges hd hu hk hc hg he hw hdm' (hT.trans hRE) hED ht
  refine Or.inr ⟨T,hT,ht,hn,Y,hY,hy,fun i hi U τ hU hv => ?_⟩
  have hl := hdm'.low_slabs (fun j => (hu.trans (hk j)).le)
    (fun j => (mk_ord_toType δ).trans_lt (hk j)) h.system (hT.trans hRE)
    (hU.enlarge hY) hv (hn i U τ (hU.enlarge hY) hv)
  refine ⟨hl,fun q hq => ?_⟩
  obtain ⟨G,l,Z,hE⟩ := ha i hi U τ hU hv q hq
  exact ⟨G,l,Z,hE,hl.late hE.packet⟩

end InfinitaryCombinatorics.PCF
