import InfinitaryCombinatorics.PCF.FloorReflectionClub

/-!
# Persistent bounded floors give a guarded edge inside that very floor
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
theorem PersistentFloor.edge (h : PersistentFloor k μ B R d)
    (hrec : ReceiverData k μ C D B P r f)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j)
    (hc : ContinuousBelow k) (hg : StrictMono k) (he : ∀ ξ < μ, ∃ j, ξ < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hdm : DominantTrace k μ B E R) (hRE : R ⊆ E) (hED : E ⊆ D)
    (hT : T ⊆ R) (ht : IsClub T) :
    ∃ i ∈ T, ∃ U τ, CutLaw (terminalFloor k B T d) i U ∧ TerminalDefect k μ U τ ∧
      ∃ G l Z, GuardedEdge k B (terminalFloor k B T d) i τ id G l Z := by
  let A := terminalFloor k B T d
  have hAR : A ⊆ R := fun _ hx => hT hx.1
  have hAE := hAR.trans hRE
  have hAD := hAE.trans hED
  have hx : TracePlateau k μ B A d := ⟨h.stationary hd hu hT ht,
    fun j hj => hc.singular hg (hrec.limits _ (hAD hj)) hu (hk j),
    fun n ν hν ho => hrec.rows n ν hν (ho.mono (hAD.trans hrec.sub)),fun _ hj => hj.2⟩
  obtain ⟨i,hi,U,τ,hU,hv,Y,hY,hY',ha⟩ := h.reflected hd hu hk hrec.system hT ht hx
  have hdom := hdm _ _ _ (hU.enlarge hAR) hv
  have htop := hdom.2.1
  have h0 (t) := (hu.trans (hk t)).le
  have hp (t) := (mk_ord_toType δ).trans_lt (hk t)
  have hlim := hrec.limits i (hED (hRE (hT hi)))
  obtain ⟨G,hG⟩ := GuardedLabels.exists_cover h0 hp hrec.system hv.below hU.strict_limit.1 hx.rows id
  have hf := hG.support h0 hp hw hrec.system FloorSchedule.diagonal
    (fun t ht' => hdom.1 t (hAE ht')) ha hY hY' hv
  obtain ⟨l,Z,hr⟩ := hG.receiver h0 hp hg hc he hlim (hc.singular hg hlim hu (hk i)) hw hv hf
  refine ⟨i,hi,U,τ,hU,hv,G,l,Z,hG,hf,hr,hG.readout hU,fun W hW => ?_⟩
  choose c _ hc' using fun x => ultra_tcf_indexed (a := horizontalRow k 0)
    (fun t => rowArray_regular h0 (t,0)) (hW.law x).ultra
  exact ⟨c,fun x => ⟨hc' x,hdm.on_cut hRE htop hv.below ⟨W x,(hW.law x).enlarge hAR,hc' x⟩⟩,
    fun H hu' hs hv' => ⟨hW.join hu',
      hW.margin h0 hp hrec.system FloorSchedule.diagonal hAE htop hu' hs hv',
      hW.profile h0 hp hrec.system FloorSchedule.diagonal hAE htop hc' hu' hs hv'⟩⟩

end InfinitaryCombinatorics.PCF
