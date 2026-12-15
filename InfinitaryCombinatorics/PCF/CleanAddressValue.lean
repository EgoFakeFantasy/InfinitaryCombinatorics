import InfinitaryCombinatorics.PCF.AddressLawGuard

/-!
# Every surviving pure profile on the same cofinal trace has true cofinality modulo finite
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
theorem PureProfile.countable_lt (h : PureProfile k V s) (hk : ∀ j, ℵ₀ ≤ k j)
    (hv : (V j).IsUltrafilterDual) (n : ULift.{u} ℕ) :
    #(ULift.{u} ℕ) < s j n := by
  simp only [mk_uLift,mk_nat,lift_aleph0]
  have hon : OnSupport (pairedRow k (fun _ => n.down)) univ (s j n) :=
    ⟨V j,hv,hv.1,h j n⟩
  obtain ⟨x,_,hx⟩ := hon.lower (fun t => rowArray_regular hk (t,n.down+1))
  exact ((hk x).trans_lt (lt_finStep_succ _ _)).trans_le hx

theorem SurvivesBand.value (h : SurvivesBand k B R i τ F (s j))
    (hs : PureProfile k V s) (hv : ∀ t, (V t).IsUltrafilterDual)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) (hc : PurifiedBand k B R i τ F Z) :
    SpectralTrace (s j) (heightFr Z) τ τ := by
  classical
  haveI : Nonempty (Point δ) := ⟨j⟩
  have tr := hc.trace hk hp hB (h.proper hc.cofinal)
  obtain ⟨d,hd⟩ := h
  choose! z hz he using hd
  let p (n : ULift.{u} ℕ) := (z n.down,n.down+1)
  have hr (x) : #(ULift.{u} ℕ) < rowArray k x := by
    simp only [mk_uLift,mk_nat,lift_aleph0]
    rcases x with ⟨t,_|n⟩
    · exact (hk t).trans_lt ((lt_omegaStep _).trans (Order.lt_succ _))
    exact (hk t).trans_lt (lt_finStep_succ _ _)
  have ht (L : Ideal (ULift.{u} ℕ)) (hu : L.IsUltrafilterDual) (hl : (heightFr Z).Le L) :
      HasTrueCofinality (frame (s j) L) (length τ) := by
    have hW := hu.pushforward p
    have hle : (bandIdeal k B R i τ F Z).Le (L.pushforward p) := by
      rintro _ ⟨a,ha⟩
      refine hl _ ⟨max a d,?_⟩
      intro n hn hzn
      exact ha n (le_of_max_le_left hn) hzn _ (hz n (le_of_max_le_right hn))
    obtain ⟨γ,hγ,he'⟩ := ultra_tcf_indexed (rowArray_regular hk) hW
    have hlh := tr.1 _ hW hle _ he'
    have hγτ : γ = τ := le_antisymm hlh.2 hlh.1
    have hq := (readout_tcf_iff p (rowArray_regular hk) hr hu _).mp he'
    have hEq : L.Eventually fun n => (rowArray k ∘ p) n = s j n :=
      L.eventually_mono ((freeHeights_of_extends hu hl).tail d) fun n hn => (he _ hn).symm
    exact hγτ ▸ tcf_of_eventual_eq (fun n => rowArray_regular hk (p n))
      (hs.regular hk hv j) hu.1 hγ hEq hq
  refine ⟨?_,fun _ => tcf_of_all_extensions (hs.regular hk hv j)
    (hs.countable_lt hk (hv j)) (heightFr_proper hc.cofinal) ht⟩
  intro L hu hl γ hγ
  exact ⟨(unique_tcf _ (ht L hu hl) hγ).le,(unique_tcf _ hγ (ht L hu hl)).le⟩

end InfinitaryCombinatorics.PCF
