import InfinitaryCombinatorics.PCF.GuardedEdge

/-!
# Lifting all prescribed height laws back to the source terminal row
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
theorem ReceiverData.guarded_edges (h : ReceiverData k μ C D B P r f)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j)
    (hc : ContinuousBelow k) (hg : StrictMono k) (he : ∀ ξ < μ, ∃ j, ξ < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hdm : DominantTrace k μ B E R) (hRE : R ⊆ E) (hED : E ⊆ D) (hR : IsClub R) :
    ∃ T ⊆ R, IsClub T ∧ ∀ i ∈ T, ∀ U τ, CutLaw T i U → TerminalDefect k μ U τ →
      ∀ q, FloorSchedule q → ∃ G l Z, GuardedEdge k B R i τ q G l Z := by
  obtain ⟨T,ht,hT,ha⟩ := h.reflect_subclub hd hu hk hg hc hw hR (hRE.trans hED)
  refine ⟨T,ht,hT,fun i hi U τ hU hv q hq => ?_⟩
  have hl := hU.enlarge ht
  have hdom := hdm _ _ _ hl hv
  have htop := hdom.2.1
  have h0 (t) := (hu.trans (hk t)).le
  have hp (t) := (mk_ord_toType δ).trans_lt (hk t)
  have hlim := h.limits i (hED (hRE (ht hi)))
  obtain ⟨G,hG⟩ := GuardedLabels.exists_cover h0 hp h.system hv.below hl.strict_limit.1
    (R := R) (fun n ν hν ho => h.rows n ν hν (ho.mono (hRE.trans (hED.trans h.sub)))) q
  have hf := hG.support h0 hp hw h.system hq (fun t ht' => hdom.1 t (hRE ht')) ha hi hU hv
  obtain ⟨l,Z,hr⟩ := hG.receiver h0 hp hg hc he hlim (hc.singular hg hlim hu (hk i)) hw hv hf
  refine ⟨G,l,Z,hG,hf,hr,hG.readout hl,fun W hW => ?_⟩
  choose c _ hc' using fun x => ultra_tcf_indexed (a := horizontalRow k 0)
    (fun t => rowArray_regular h0 (t,0)) (hW.law x).ultra
  exact ⟨c,fun x => ⟨hc' x,hdm.on_cut hRE htop hv.below ⟨W x,hW.law x,hc' x⟩⟩,
    fun H hu' hs hv' => ⟨hW.join hu',hW.margin h0 hp h.system hq hRE htop hu' hs hv',
      hW.profile h0 hp h.system hq hRE htop hc' hu' hs hv'⟩⟩

end InfinitaryCombinatorics.PCF
