import InfinitaryCombinatorics.PCF.ReflectedSquareMenu

/-!
# A normal-height witness captures one entire inner generator on stationary many cuts
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν κ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j t : Point δ} {A C E S : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {n m : ℕ}
  {w : Point κ → Point δ} {T : Set (Point κ)} {L : Cardinal.{u}}

theorem ContinuousCut.squareCapture (hw : ContinuousCut w i)
    (hr : κ.IsRegular) (hh : ℵ₀ < κ) (hκ : κ = Order.cof (Iio i))
    (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hg : StrictMono k)
    (hc : ContinuousBelow k) (hG : JechSystem (squareSample k) G)
    (hlim : Order.IsSuccLimit i) (hT : PcfProject.Stationary T) (n : ℕ) :
    ∃ R ⊆ T, PcfProject.Stationary R ∧ ∃ ν ≤ omegaSquareStep (k i),
      ∀ x ∈ R, G (squareCode (k (w x)) n) ⊆ G ν := by
  have hlt : κ < δ := hκ.trans_lt
    ((Order.cof_le_cardinalMk _).trans_lt (initial_small _))
  have hs := hc.singular hg hlim hu (hk i)
  have hκ' : ℵ₀ < (k i).ord.cof := hh.trans_eq (hκ.trans (hc.cof_eq_at hg hlim).symm)
  have he (ρ) (hρ : ρ < k i) : ∃ x, ∀ y ≥ x, ρ < k (w y) := by
    obtain ⟨j,hj,hj'⟩ := hc i hlim _ hρ
    obtain ⟨x,hx⟩ := hw.cofinal _ hj
    exact ⟨x,fun y hy => hj'.trans (hg (hx.trans_le (hw.normal.strictMono.monotone hy)))⟩
  let b (x) := squareCode (k (w x)) n
  have h (j) := (hu.trans (hk j)).le
  have hb (x) : (b x).IsRegular := squareCode_regular (h _) _
  have hp (x) : κ < b x := (hlt.trans (hk _)).trans (squareCode_span _ _).1
  have hb' (x) : k (w x) < b x ∧ b x < k i ∧ b x ≤ omegaSquareStep (k (w x)) :=
    ⟨(squareCode_span _ _).1,squareCode_below (h _) (hg (hw.lt x)) hs hκ' n,
      (squareCode_span _ _).2⟩
  obtain ⟨W,hW,ht,hns,ν,_,hle,hν⟩ := NormalHeight.square.stationary hr hh
    (hlt.trans (hk i)) hs (fun x => hg (hw.lt x)) (hw.pull_base hg hc) he hb hp
    (fun x _ => hb' x) hT
  let f (x) := (w x,n+1)
  have hp' (x) : #(Point κ) < squareSample k (f x) := (mk_ord_toType κ).trans_lt (hp x)
  have hgen := (hG.generates ν).comap f (squareSample_regular h) hp'
  have ha : W.Eventually (f ⁻¹' G ν) :=
    (hW.small_or_compl_small _).resolve_left (ultra_generator hb hp' hgen hW hν)
  refine ⟨T ∩ (f ⁻¹' G ν),inter_subset_left,?_,ν,hle,
    fun x hx => hG.transitive ν (f x) hx.2⟩
  by_contra hn
  exact (hW.small_iff_not_eventually _).mp
    (hns _ ((nonstationary_iff_not_stationary _).mpr hn)) (W.eventually_and ht ha)

end InfinitaryCombinatorics.PCF
