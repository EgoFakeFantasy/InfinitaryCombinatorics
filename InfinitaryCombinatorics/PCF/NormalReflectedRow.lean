import InfinitaryCombinatorics.PCF.TowerNonreflection

/-!
# Normal height witnesses on a reflected set, without a tower
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {D : Set (Iio i)} {I : Type u} {K : Ideal I} {e : I → Point δ} {v : I → ℕ}
  {F : Cardinal.{u} → Cardinal.{u}}
/-- Realize the upper bound by a tail law on the given set.
Only the part below the cut has to lie under the envelope. -/
theorem NormalHeight.at_reflection (hF : NormalHeight F) (hu : ℵ₀ < δ)
    (hp : ∀ j, #(Point δ) < k j) (hg : StrictMono k) (hc : ContinuousBelow k)
    (hi : ℵ₀ < Order.cof (Iio i)) (href : ReflectsAt S i)
    (hb : ∀ j, (b j).IsRegular ∧ #(Point δ) < b j)
    (hstep : ∀ j < i, k j < b j ∧ b j < k i ∧ b j ≤ F (k j)) :
    ∃ U, CutLaw S i U ∧ ∃ ν, ν ≤ F (k i) ∧
      HasTrueCofinality (frame b U) (length ν) := by
  have hk (j) : δ < k j := (mk_ord_toType _).symm.trans_lt (hp j)
  have hi' := one_lt_aleph0.trans hi
  have hlim := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ S) (initial_acc hi' (stationary_isCofinal href)))
  let κ := Order.cof (Iio i)
  have hlt : κ < #(Point δ) :=
    (Order.cof_le_cardinalMk _).trans_lt ((initial_small _).trans_eq (mk_ord_toType _).symm)
  obtain ⟨hr,w,hw⟩ := normal_path_to_cut (κ := κ) (i := i) rfl hi
  have he (ρ) (hρ : ρ < k i) : ∃ t, ∀ u ≥ t, ρ < k (w u) := by
    obtain ⟨j,hj,hj'⟩ := hc i hlim _ hρ
    obtain ⟨t,ht'⟩ := hw.cofinal _ hj
    exact ⟨t,fun u hu' => hj'.trans (hg (ht'.trans_le (hw.normal.strictMono.monotone hu')))⟩
  obtain ⟨W,hW,hwS,hle,ν,hν,hbν,hval⟩ := hF.stationary hr hi (hlt.trans (hp i))
    (hc.singular hg hlim hu (hk i)) (fun t => hg (hw.lt t)) (hw.pull_base hg hc)
    he (b := fun t => b (w t)) (fun t => (hb _).1) (fun t => hlt.trans (hb _).2)
    (fun t _ => hstep _ (hw.lt t))
    (hw.reflected hr href)
  refine ⟨W.pushforward w,⟨hW.pushforward w,?_,?_⟩,ν,hbν,?_⟩
  · exact W.eventually_mono hwS (fun t ht' => ⟨ht',hw.lt t⟩)
  · intro j hj
    obtain ⟨t,ht'⟩ := hw.cofinal j hj
    have hh : (pointNS hr hi).Eventually fun u => t ≤ u :=
      (pointNS_normal hr hi).2 _ ⟨_,isClub_Ici t,fun _ hle' hn => hn hle'⟩
    exact W.eventually_mono (hle _ hh)
      (fun _ h' => ht'.trans_le (hw.normal.strictMono.monotone h'))
  exact tcf_pushforward_of_small_fibres w (fun _ => rfl) (fun j => (hb j).1)
    (fun j => (mk_set_le {t | w t = j}).trans_lt
      ((mk_ord_toType _).trans_lt (hlt.trans (hb j).2))) hW.1 hν hval

end InfinitaryCombinatorics.PCF
