import InfinitaryCombinatorics.PCF.Sh805.CutWindows

/-!
# Recognizing the actual maximum of a terminal prefix
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

section PlateauComparison

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d e : ℕ} {D : Set (Point δ)}
  {P : ℕ → Set (Point δ)} {r : ℕ → ℕ}

theorem TracePlateau.lower (h : TracePlateau k μ B E d)
    (hm : μ.IsSingular) (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hb : ∀ j, k j < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hB : JechSystem (rowArray k) B) (hi : Order.IsSuccLimit i)
    (hU : CutLaw E i U)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ)) :
    horizontalRow k 0 i ≤ τ := by
  have h0 (j) := (hu.trans (hk j)).le
  have hp (j) := (mk_ord_toType δ).trans_lt (hk j)
  obtain ⟨ν,hν,hv⟩ := ultra_tcf_indexed (a := horizontalRow k 0)
    (fun j => rowArray_regular h0 (j,0)) hU.ultra
  have hτ : τ.IsRegular := unique_tcf _ hv ht ▸ hν
  change Order.succ (omegaStep (k i)) ≤ τ
  apply Order.succ_le_of_lt
  refine lt_of_le_of_ne ?_ fun he => (omegaStep_singular (h0 i)).not_isRegular (he.symm ▸ hτ)
  by_contra! hn
  obtain ⟨n,hn⟩ := below_omegaStep hn
  let m := max n d
  obtain ⟨ρ,_,hρ⟩ := ultra_tcf_indexed (a := pairedRow k (fun _ => m))
    (fun j => finStep_regular (h0 j) m) hU.ultra
  have hge := hU.pure hm h0 hb hc hg hi (hc.singular hg hi hu (hk i)) h.rows m hρ
  have hle := h.pure_le_terminal h0 hp hB hU ht (le_max_right _ _) hρ
  exact hn.not_ge (((finStep_strictMono _).monotone
    (Nat.succ_le_succ (le_max_left n d))).trans (hge.trans hle))

end PlateauComparison

section NestedReceivers

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d e : ℕ} {D : Set (Point δ)}
  {P : ℕ → Set (Point δ)} {r : ℕ → ℕ}

theorem CutLaw.on_prefix (h : CutLaw E i U)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ)) :
    OnSupport (horizontalRow k 0) (E ∩ Iio i) τ :=
  ⟨U,h.ultra,fun hn => (h.ultra.small_iff_not_eventually _).mp hn h.sites,ht⟩

end NestedReceivers

section DominatingPrefix

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d e : ℕ} {D : Set (Point δ)}
  {P : ℕ → Set (Point δ)} {r : ℕ → ℕ}

def PrefixTop (k : Point δ → Cardinal.{u}) (E : Set (Point δ))
    (i : Point δ) (τ : Cardinal.{u}) : Prop :=
  OnSupport (horizontalRow k 0) (E ∩ Iio i) τ ∧
    ∀ ν, OnSupport (horizontalRow k 0) (E ∩ Iio i) ν → ν ≤ τ

theorem PrefixTop.unique (h : PrefixTop k E i τ) (h' : PrefixTop k E i ν) :
    τ = ν := le_antisymm (h'.2 _ h.1) (h.2 _ h'.1)

theorem CutLaw.prefix_top (h : CutLaw E i U)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ))
    (hc : ∀ l ∈ E, l < i → (l,0) ∈ B τ) : PrefixTop k E i τ := by
  refine ⟨h.on_prefix ht,?_⟩
  rintro ν ⟨V,hv,hs,hν⟩
  exact terminal_le_of_mem hk hp hB hv hν
    (V.eventually_mono ((hv.small_or_compl_small _).resolve_left hs)
      fun j hj => hc j hj.1 hj.2)

end DominatingPrefix

section DominantCutLabels

variable {δ μ τ ν γ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j : Point δ} {C E T R D : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {n d N : ℕ}
  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {s : Point δ → ULift.{u} ℕ → Cardinal.{u}}
  {F : Set Cardinal.{u}} {Z Y : Set ℕ} {L : Ideal (ULift.{u} ℕ)}
  {K : Ideal (Point δ × ℕ)}
  {A X : Set (Point δ)} {W : Ideal (Point δ)} {a : ULift.{u} ℕ → Cardinal.{u}}
  {x : ℕ → Point δ} {z : ℕ → Set ℕ} {q : ℕ → Cardinal.{u}}
  {Y₀ : ℕ → Set (Point δ)} {a₀ : ℕ → Cardinal.{u}} {d₀ : ℕ}
  {H : ℕ → Point δ → Ideal (Point δ)} {c : ℕ → Point δ → Cardinal.{u}}
  {s₀ : ℕ → Point δ} {κ : Cardinal.{u}} {R₀ : Set (Point δ)}
  {J : Point δ → ℕ → Point δ → Ideal (Point δ)}
  {M : Point δ → ℕ} {Z₀ : Point δ → Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {Q S A₁ D₁ E₁ : Set (Point δ)}
  {A₀ : Set (Point δ × ℕ)}

theorem terminal_tcf_support
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hu : U.IsUltrafilterDual)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ))
    (he : U.Eventually fun j => (j,0) ∈ A₀) :
    OnSupport (rowArray k) A₀ τ := by
  let z (j : Point δ) := (j,0)
  have hp' (x) : #(Point δ) < rowArray k x := by
    rcases x with ⟨j,_|n⟩
    · exact (hp j).trans ((lt_omegaStep _).trans (Order.lt_succ _))
    exact (hp j).trans (lt_finStep_succ _ n)
  exact ⟨U.pushforward z,hu.pushforward z,
    fun hn => ((hu.pushforward z).small_iff_not_eventually _).mp hn he,
    (readout_tcf_iff z (rowArray_regular hk) hp' hu τ).mpr ht⟩

theorem terminal_tcf_possible
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hu : U.IsUltrafilterDual)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ)) :
    Possible (rowArray k) τ := by
  obtain ⟨W,hw,_,ht'⟩ := terminal_tcf_support (A₀ := univ)
    hk hp hu ht (U.eventually_of_forall fun _ => trivial)
  obtain ⟨ν,hν,hv⟩ := ultra_tcf_indexed (rowArray_regular hk) hw
  exact ⟨unique_tcf _ hv ht' ▸ hν,W,hw,ht'⟩

end DominantCutLabels

end InfinitaryCombinatorics.PCF
