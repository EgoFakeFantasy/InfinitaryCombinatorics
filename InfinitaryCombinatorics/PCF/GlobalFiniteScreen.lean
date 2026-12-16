import InfinitaryCombinatorics.PCF.AddressLawSpectrum

/-!
# A finite band detects true readout over a cofinal proper law
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}
  {x : CutFiber P} {m : CutFiber P → ℕ}
  {D : Set (Point δ)} {p : CutFiber P → ℕ → AddressBook δ}
  {p' : CutFiber (HighContact k E a) → ℕ → AddressBook δ}

  {T S : Set (Point δ)} {j : Point δ} {r b : ℕ} {X : Type u} {L : Ideal X}
  {z : X → Point δ × ℕ} {f : Point δ → ℕ} {ρ : Cardinal.{u}}

theorem CutRowData.top_screen (h : CutRowData k μ G C)
    (hs : #X ≤ δ) (hl : L.IsProper)
    (hc : ∀ ξ < μ, L.Eventually (fun x => ξ < k (z x).1)) (r : ℕ) :
    HasTrueCofinality (frame (rowArray k ∘ z) L) (length (finStep μ (r+1))) ↔
      L.Eventually (fun x => LabelScreen G μ (finStep μ (r+1)) (z x)) := by
  have hr := rowArray_regular h.aleph
  have hp (t : Point δ × ℕ) : δ < rowArray k t :=
    (h.large t.1).trans (base_lt_horizontalRow k t.2 t.1)
  rw [h.system.readout_iff hr (fun t => h.pair_small.trans_lt (hp t))
    (fun t => hs.trans_lt (hp t)) hl z]
  constructor
  · rintro ⟨he,ha⟩
    have hb := eventually_lower_finStep (P := fun x ν => z x ∉ G ν)
      ha (finStep_lt_omegaStep μ (r+1))
    exact L.eventually_and he hb
  intro he
  refine ⟨L.eventually_mono he (fun _ hx => hx.1),?_⟩
  intro ν hn
  rcases lt_trichotomy ν μ with hv|rfl|hv
  · exact L.eventually_mono (hc _ hv) fun x hx hh =>
      ((hx.trans (base_lt_horizontalRow k (z x).2 (z x).1))).not_ge
        ((h.system.generates _).le hr hh)
  · rw [h.system.empty _ (fun hz => h.singular.not_isRegular hz.1)]
    exact L.eventually_of_forall fun _ => notMem_empty _
  exact L.eventually_mono he fun _ hx => hx.2 _ hv hn

end InfinitaryCombinatorics.PCF
