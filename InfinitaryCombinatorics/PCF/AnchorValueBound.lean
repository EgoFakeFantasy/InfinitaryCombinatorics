import InfinitaryCombinatorics.PCF.HeightTraceOrder

/-!
# Simultaneous upper bounds for all free heights at each selected anchor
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
theorem TerminalPanel.all_bounds (h : TerminalPanel k μ B R i U V b)
    (hs : PureProfile k V s) (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) :
    U.Eventually fun j => ∀ Z ν, HeightHit (s j) Z ν → ν ≤ b j := by
  apply U.eventually_mono h.anchored
  rintro j ⟨Y,_,w,hp',hv,_⟩ Z ν ⟨L,hL,hl,ht⟩
  have hfree := freeHeights_of_extends hL hl
  have hval := hs.heights hk hp hv.ultra hfree ht
  apply hB.tcf_le_of_mem (hfree.left hv.ultra) hval
  apply (Ideal.fubini_eventually_iff L (heightSlice (V j)) _).mpr
  apply L.eventually_mono (hfree.tail w)
  intro n hn
  have hb := terminal_generator_large hk hp hB hv.ultra (h.value j)
  change (V j).Eventually fun t => (t,n.down+1) ∈ B (b j)
  exact (V j).eventually_mono ((V j).eventually_and hv.sites hb)
    fun t h' => hB.transitive _ (t,0) h'.2 (hp'.tail t h'.1.1 _ hn)

theorem PureProfile.above_block (hs : PureProfile k V s)
    (hk : ∀ j, ℵ₀ ≤ k j) (hv : ∀ t, (V t).IsUltrafilterDual)
    (he : BlockRowsBelow k i τ n (V j)) (hh : HeightHit (s j) Z ν) :
    omegaStep^[n] (k i) < ν := by
  obtain ⟨_,_,_,d,hd⟩ := he
  obtain ⟨L,hL,hl,ht⟩ := hh
  have hp := (freeHeights_of_extends hL hl).tail d
  have hon : OnSupport (s j) {m | d ≤ m.down} ν :=
    ⟨L,hL,fun h' => (hL.small_iff_not_eventually _).mp h' hp,ht⟩
  obtain ⟨m,hm,hm'⟩ := hon.lower (hs.regular hk hv j)
  obtain ⟨x,hx,_,_,he'⟩ := hd m.down hm
  exact ((hx.trans_lt (lt_finStep_succ _ _)).trans_le
    ((unique_tcf _ he' (hs j m)).le.trans hm'))

end InfinitaryCombinatorics.PCF
