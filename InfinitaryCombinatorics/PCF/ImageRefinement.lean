import InfinitaryCombinatorics.PCF.ImageRepresentations

/-!
# Refinement modulo a prescribed ideal

Eisworth, *Covering numbers and pcf theory*, Theorem 3.
The exceptional coordinates can depend on the node. We only need
their union over the small tree chosen for the current list.
-/
namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X Y : Type u} {κ σ M : Cardinal.{u}}
variable {A : Ideal Y} {a : I → Cardinal.{u}} {D : Set (Section a)}

/-- Select for a partially defined list, with one A-small error.
The extension of p outside Z does not need an extra label. -/
theorem ImageCofinal.select (h : ImageCofinal A a σ D) (hc : SetIdeal.CompleteBelow A σ)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #Y < a i) (hs : 0 < σ)
    (Z : Set Y) (p : Z → I) (v : ∀ z, Point (a (p z))) :
    ∃ F : Set D, #F < σ ∧ A.Eventually fun y =>
      ∀ h : y ∈ Z, ∃ d ∈ F, v ⟨y,h⟩ ≤ d.val (p ⟨y,h⟩) := by
  classical
  by_cases hZ : A.Small (· ∈ Z)
  · exact ⟨∅,by simpa using hs,A.subset_small hZ fun y hy =>
      Classical.byContradiction fun hn => hy fun hz => (hn hz).elim⟩
  obtain ⟨y,hy⟩ : Z.Nonempty := by
    by_contra hn
    exact hZ (A.subset_small A.empty_small fun x hx => hn ⟨x,hx⟩)
  let q (x : Y) := if he : x ∈ Z then p ⟨x,he⟩ else p ⟨y,hy⟩
  let J := (A.localize (· ∈ Z)).pushforward q
  have hj : J.IsProper := ((A.localize_isProper_iff (· ∈ Z)).mpr hZ).pushforward q
  have he : ExtendsImage A J := ⟨q,fun _ he => A.le_localize (· ∈ Z) _ he⟩
  have bound (k : I) : ∃ b : Point (a k), ∀ (i : Z) (hi : p i = k), (hi ▸ v i) < b := by
    let e : {i : Z // p i = k} → Point (a k) := fun i => i.2 ▸ v i.1
    obtain ⟨b,hb⟩ := strict_bound (hr k)
      ((mk_subtype_le _).trans_lt ((mk_set_le Z).trans_lt (hp k))) e
    exact ⟨b,fun i hi => hb ⟨i,hi⟩⟩
  choose g hg using bound
  obtain ⟨F,hF,hg'⟩ := h J hj (complete_pushforward (complete_localize hc Z) q) he g
  refine ⟨F,hF,A.subset_small hg' ?_⟩
  intro x hx
  obtain ⟨hx,hx'⟩ := not_forall.mp hx
  refine ⟨?_,hx⟩
  change ¬ ∃ d ∈ F, g (q x) < d.val (q x)
  rw [show q x = p ⟨x,hx⟩ from dif_pos hx]
  rintro ⟨d,hd,hlt⟩
  exact hx' ⟨d,hd,(hg _ ⟨x,hx⟩ rfl).le.trans hlt.le⟩

/-- Theorem 3 (1) ≤ (2), at the level of arbitrary upper bounds. -/
theorem imageCover_of_spectrum (hc : SetIdeal.CompleteBelow A σ)
    (ht : #Y ≤ κ) (hl : κ < #X) (hk : ℵ₀ ≤ κ) (hs : σ.IsRegular) (hu : ℵ₀ < σ)
    (hm : #X ≤ M) (hb : ∀ τ ∈ ImageSpectrum A #X κ σ, τ ≤ M) :
    ImageCoverBound A X κ σ M := by
  change ListCoverBound (T := Y → X) (Z := fun _ => Y) (fun _ => A) (fun g => g) κ σ M
  apply listCover_of_products hk hl hs hu hm (fun _ => hc)
  intro I a hi hin hr hmin hle
  obtain ⟨D,hD,h⟩ := (imageCofinal_iff (A := A) (M := M) hr
    (fun i => hi.trans_lt (hmin i)) hs).mpr fun τ hτ =>
      hb τ ⟨I,a,hi,hin,hr,hmin,hle,hτ⟩
  exact ⟨D,hD,fun _ => h.select hc hr (fun i => ht.trans_lt (hmin i)) hs.pos⟩

/-- Theorem 3 (1) = (2). The spectrum is bounded even if no
presentation of the full interval has been chosen. -/
theorem imageCov_eq_spectrum (hj : A.IsProper) (hc : SetIdeal.CompleteBelow A σ)
    (hs : σ.IsRegular) (hu : ℵ₀ < σ) (hst : σ ≤ #Y) (ht : #Y ≤ κ) (hl : κ < #X) :
    imageCov A X κ σ = sSup (ImageSpectrum A #X κ σ) := by
  have hk := hs.aleph0_le.trans (hst.trans ht)
  have h1 := one_lt_aleph0.trans hu
  have spec := imageCov_spec A X ht h1
  have cover : ImageCoverBound A X κ σ (imageCov A X κ σ) := spec.1
  refine le_antisymm (spec.2 (imageCover_of_spectrum hc ht hl hk hs hu
    (imageSpectrum_base hj hk hl) (fun _ h =>
      le_csSup (imageSpectrum_bdd A (hk.trans_lt hl).ne_bot) h))) (csSup_le' ?_)
  rintro τ ⟨I,a,_,_,hr,ha,hb,h⟩
  exact (h.product_le hr h1).trans (cover.product_le hr ha hb h1)

/-- Eisworth's covering formula with the prescribed ideal in both
the covering and every representing product, Theorem 3 (1) = (3). -/
theorem image_cov_pp (hj : A.IsProper) (hc : SetIdeal.CompleteBelow A σ)
    (hs : σ.IsRegular) (hu : ℵ₀ < σ) (hst : σ ≤ #Y) (ht : #Y ≤ κ) (hl : κ < #X) :
    imageCov A X κ σ = #X + sSup (ImageValues A #X κ σ) :=
  (imageCov_eq_spectrum hj hc hs hu hst ht hl).trans
    (imageSpectrum_eq hj (hs.aleph0_le.trans (hst.trans ht)) ht hl)

/-- Theorem 3 (1) = (4). The full product need not be progressive,
and the enumeration of the interval may even repeat labels. -/
theorem imageCov_eq_cofinality (hj : A.IsProper) (hc : SetIdeal.CompleteBelow A σ)
    (hs : σ.IsRegular) (hu : ℵ₀ < σ) (hst : σ ≤ #Y) (ht : #Y ≤ κ) (hl : κ < #X)
    (hr : ∀ i, (a i).IsRegular) (ha : ∀ i, κ < a i) (hb : ∀ i, a i ≤ #X)
    (hall : ∀ ρ, ρ.IsRegular → κ < ρ → ρ ≤ #X → ρ ∈ range a) :
    imageCov A X κ σ = imageCofinality A a σ := by
  have h1 := one_lt_aleph0.trans hu
  have cover : ImageCoverBound A X κ σ (imageCov A X κ σ) := (imageCov_spec A X ht h1).1
  refine le_antisymm ?_ (cover.product_le hr ha hb h1)
  rw [imageCov_eq_spectrum hj hc hs hu hst ht hl]
  exact csSup_le' fun _ h => imageSpectrum_product_le h hr ha hall h1

end InfinitaryCombinatorics.PCF
