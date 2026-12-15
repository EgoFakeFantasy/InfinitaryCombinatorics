import InfinitaryCombinatorics.PCF.AvoidedLowBand

/-!
# The original panel still lands in every sufficiently high clean layer
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν γ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j : Point δ} {C E T R D : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {n d N : ℕ}
  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {s : Point δ → ULift.{u} ℕ → Cardinal.{u}}
  {F : Set Cardinal.{u}} {Z Y : Set ℕ} {L : Ideal (ULift.{u} ℕ)}
  {K : Ideal (Point δ × ℕ)}
def SurvivesBand (k : Point δ → Cardinal.{u}) (B : Cardinal.{u} → Set (Point δ × ℕ))
    (R : Set (Point δ)) (i : Point δ) (τ : Cardinal.{u}) (F : Set Cardinal.{u})
    (a : ULift.{u} ℕ → Cardinal.{u}) : Prop :=
  ∃ d, ∀ n ≥ d, ∃ x ∈ cleanLayer k B R i τ F n, a ⟨n⟩ = finStep (k x) (n+1)

theorem ExactPanel.survives (h : ExactPanel k μ B R i U τ V b) (hs : PureProfile k V s)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual) (ht : TerminalDefect k μ U τ)
    (hf : F.Finite) (hl : ∀ ν ∈ F, ν < τ) :
    U.Eventually fun j => SurvivesBand k B R i τ F (s j) := by
  have hmem := terminal_generator_large hk hp hB
    (hu.fubini V (fun j => (h.law j).ultra)) h.joint_value
  have hj := (Ideal.fubini_eventually_iff U V _).mp hmem
  apply U.eventually_mono (U.eventually_and (U.eventually_and h.anchored hj)
    (U.eventually_and (h.exits 0) (ht.avoid_band hk hp hw hB hu hf hl)))
  rintro j ⟨⟨⟨Y,_,w,hp',hy,ha⟩,hj⟩,⟨_,_,_,d,hd⟩,a,hm⟩
  refine ⟨max w (max d a),?_⟩
  intro n hn
  obtain ⟨x,_,hx,_,hv⟩ := hd n (le_of_max_le_left (le_of_max_le_right hn))
  have hV := (h.law j).ultra
  refine ⟨x,⟨?_,?_,hx,⟨V j,h.law j,hv⟩⟩,unique_tcf _ (hs j ⟨n⟩) hv⟩
  · have hW := hV.pushforward (fun t => (t,n+1))
    have he : ((V j).pushforward (fun t => (t,n+1))).Eventually (B τ) :=
      (V j).eventually_mono ((V j).eventually_and hy.sites hj) fun t h' =>
        hB.transitive _ (t,0) h'.2 (hp'.tail t h'.1.1 n (le_of_max_le_left hn))
    exact (hB.closed τ).subset ⟨_,hW,fun hh => (hW.small_iff_not_eventually _).mp hh he,
      (raw_height_iff hk hp hV (fun _ => n) _).mpr hv⟩
  exact fun ν hν => ha.low_omitted hk hp hB hV hv ((hl ν hν).trans ht.below)
    (hm n (le_of_max_le_right (le_of_max_le_right hn)) ν hν)

end InfinitaryCombinatorics.PCF
