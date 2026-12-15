import InfinitaryCombinatorics.PCF.LowHeightMinimum

/-!
# One rising step with point and entire old label excluded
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
  {A X : Set (Point δ)} {W : Ideal (Point δ)} {a : ULift.{u} ℕ → Cardinal.{u}}
  {x : ℕ → Point δ} {z : ℕ → Set ℕ} {q : ℕ → Cardinal.{u}}
structure RisingStep (k : Point δ → Cardinal.{u}) (s : Point δ → ULift.{u} ℕ → Cardinal.{u})
    (T : Set (Point δ)) (i : Point δ) (τ : Cardinal.{u}) (P : ℕ → Set (Point δ))
    (n : ℕ) (A A' : HeightRectangle U Z) (j : Point δ) (ν : Cardinal.{u}) : Prop where
  mem : j ∈ A.sites
  mark : j ∈ P n
  site : j ∈ T ∩ Iio i
  lower : omegaStep^[n] (k i) < ν
  upper : ν < τ
  occurs : HeightHit (s j) A.heights ν
  actual : SpectralTrace (s j) (heightFr A'.heights) ν ν
  sub : A'.heights ⊆ A.heights
  beyond : ∀ y ∈ A'.sites, j < y
  jump : ∀ γ, RectangleHit s A'.sites A'.heights γ → ν < γ

theorem ExactPanel.rising_step (h : ExactPanel k μ B R i U τ V b) (hs : PureProfile k V s)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hU : CutLaw T i U)
    (ht : TerminalDefect k μ U τ) (hl : PersistentLows s U τ Z)
    (hP : ∀ n, U.Eventually (P n))
    (n : ℕ) (D : HeightRectangle U Z) :
    ∃ D' j ν, RisingStep k s T i τ P n D D' j ν := by
  have hV (j) := (h.law j).ultra
  let X := {x ∈ D.sites | x ∈ P n ∧ x ∈ T ∩ Iio i ∧ BlockRowsBelow k i τ n (V x)}
  have hX : U.Eventually X := U.eventually_and D.large
    (U.eventually_and (hP n) (U.eventually_and hU.sites (h.exits n)))
  obtain ⟨j,hj,ν,hν,hit,⟨W,hw',hc,hc'⟩,hmin⟩ := hl.minimum
    (hs.regular hk hV) (fun x => hs.countable_lt hk (hV x)) D.sub D.cofinal hX
  let X' := {x ∈ X | j < x ∧ ∀ Y, ¬ HeightHit (s x) Y ν}
  have hX' : U.Eventually X' := U.eventually_and hX (U.eventually_and
    (hU.finalSeg j hj.2.2.1.2) (h.reject_value hs hk hp hw hB hU.ultra ht hν))
  refine ⟨⟨X',hX',W,hw'.trans D.sub,hc⟩,j,ν,hj.1,hj.2.1,hj.2.2.1,
    hs.above_block hk hV hj.2.2.2 hit,hν,hit,hc',hw',fun _ h' => h'.2.1,?_⟩
  rintro γ ⟨x,hx,hg⟩
  exact lt_of_le_of_ne (hmin γ ⟨x,hx.1,hg.sub hw'⟩) (fun he => hx.2.2 W (he ▸ hg))

end InfinitaryCombinatorics.PCF
