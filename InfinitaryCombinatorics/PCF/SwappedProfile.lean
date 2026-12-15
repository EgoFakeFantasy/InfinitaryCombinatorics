import InfinitaryCombinatorics.PCF.AnchoredTranspose

/-!
# The very same value for both orders and for the profile of the swapped inner products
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


  {S' : Set ℕ} {N : ℕ} {X' : Ideal (Point δ)} {L : Ideal (ULift.{u} ℕ)}
  {J : Point δ → Ideal (ULift.{u} ℕ)} {H : Point δ → Ideal (Point δ × ℕ)}
  {c : Point δ → Cardinal.{u}} {s : Point δ → ULift.{u} ℕ → Cardinal.{u}}
  {t : ℕ → Fin N → Cardinal.{u}}
structure JointOrders (k : Point δ → Cardinal.{u}) (U : Ideal (Point δ))
    (τ : Cardinal.{u}) (V : Point δ → Ideal (Point δ)) (b : Point δ → Cardinal.{u})
    (s : Point δ → ULift.{u} ℕ → Cardinal.{u}) (J : Point δ → Ideal (ULift.{u} ℕ))
    (c : Point δ → Cardinal.{u}) : Prop where
  regular : ∀ j, (c j).IsRegular
  site : ∀ j, HasTrueCofinality (frame (rowArray k) (sitesOutside (V j) (J j))) (length (b j))
  pure : ∀ j, HasTrueCofinality (frame (s j) (J j)) (length (c j))
  height : ∀ j, HasTrueCofinality (frame (rowArray k) (heightsOutside (V j) (J j))) (length (c j))
  bound : U.Eventually fun j => c j ≤ b j
  profile : HasTrueCofinality (frame c U) (length τ)
  before : HasTrueCofinality
    (frame (rowArray k) (U.fubini fun j => sitesOutside (V j) (J j))) (length τ)
  after : HasTrueCofinality
    (frame (rowArray k) (U.fubini fun j => heightsOutside (V j) (J j))) (length τ)

theorem ExactPanel.exchange (h : ExactPanel k μ B R i U τ V b) (hs : PureProfile k V s)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual)
    (hτ : TerminalDefect k μ U τ) (hJ : ∀ j, FreeHeights (J j)) :
    ∃ c, JointOrders k U τ V b s J c := by
  have hr (x) : #(Point δ) < rowArray k x := by
    rcases x with ⟨t,_|n⟩
    · exact (hp t).trans ((lt_omegaStep _).trans (Order.lt_succ _))
    exact (hp t).trans (lt_finStep_succ _ _)
  have hV (j) := (h.law j).ultra
  choose c hc hv using fun j => ultra_tcf_indexed (hs.regular hk hV j) (hJ j).ultra
  have hs' (j) := (hJ j).sites hk hp hw hB (hV j) (h.value j)
  have ht (j) := hs.heights hk hp (hV j) (hJ j) (hv j)
  have hy := h.transposed hk hp hw hB hu hτ hJ
  refine ⟨c,hc,hs',hv,ht,h.heights_cap hk hp hB hJ ht,?_,
    fubini_tcf (rowArray_regular hk) hr _ (fun j => (hJ j).right (hV j)) hs' hu h.profile_value,hy⟩
  obtain ⟨γ,_,hγ⟩ := ultra_tcf_indexed hc hu
  have hi := fubini_tcf (rowArray_regular hk) hr _
    (fun j => (hJ j).left (hV j)) ht hu hγ
  exact unique_tcf _ hi hy ▸ hγ

end InfinitaryCombinatorics.PCF
