import InfinitaryCombinatorics.PCF.TailAddressCover

/-!
# Strictly lower tail addresses on every late row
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
theorem TailAddress.prefix (h : TailAddress k R i n j) :
    OnSupport (fun t => finStep (k t) (n+1)) (R ∩ Iio i) (finStep (k j) (n+1)) := by
  obtain ⟨W,hW,hw⟩ := h
  exact ⟨W,hW.ultra,fun hn => (hW.ultra.small_iff_not_eventually _).mp hn hW.sites,hw⟩

structure TailWindow (k : Point δ → Cardinal.{u}) (B : Cardinal.{u} → Set (Point δ × ℕ))
    (R : Set (Point δ)) (i : Point δ) (τ : Cardinal.{u}) (G : ℕ → Set (Point δ)) : Prop where
  finite : ∀ n, (G n).Finite
  labels : ∀ n, ∀ t ∈ G n, (t,n+1) ∈ B τ ∧ finStep (k t) (n+1) < τ ∧ TailAddress k R i n t
  cover : ∃ d, ∀ n ≥ d, ∀ W, CutLaw R i W → (W.Eventually fun t => (t,n+1) ∈ B τ) →
    ∃ s ∈ G n, W.Eventually (RowTest k B n s)

theorem tailWindow_exists (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) (ht : τ < μ) (hi : ∃ j, j < i)
    (hr : ∀ n : ℕ, ∀ ν < μ, OnSupport (fun j => finStep (k j) (n+1)) R ν →
      ν ∈ range (fun j => finStep (k j) (n+1))) :
    ∃ G, TailWindow k B R i τ G := by
  choose Y hf hl hc using fun n => tail_address_cover hk hp hB ht hi (hr n)
  obtain ⟨a,ha⟩ := bounded_finStep_height τ
  refine ⟨fun n => {s ∈ Y n | a ≤ n},fun n => (hf n).subset inter_subset_left,?_,
    a,fun n hn W hW he => ?_⟩
  · intro n t ht'
    obtain ⟨hm,hv⟩ := hl n t ht'.1
    have ho : OnSupport (rowArray k) (B τ) (finStep (k t) (n+1)) :=
      subset_pcfClosure (rowArray_regular hk) _ hm
    exact ⟨hm,lt_of_le_of_ne (Order.lt_succ_iff.mp
      ((below_iff_onSupport (rowArray_regular hk)).mp (hB.generates _).small _ ho))
      (ha n ht'.2 _),hv⟩
  obtain ⟨s,hs,hev⟩ := hc n W hW he
  exact ⟨s,⟨hs,hn⟩,hev⟩

end InfinitaryCombinatorics.PCF
