import InfinitaryCombinatorics.PCF.NormalCofinality
import InfinitaryCombinatorics.PCF.GammaContinuity

/-!
# Normal pseudopowers and the extraction of a singular cut

Eisworth, *Covering numbers and pcf theory*, Definition 4.8 and
the extraction in Theorem 2. Distinct labels suffice to find the cut
but need not preserve normality. We pull the support back, localize
the original ideal and keep the original κ as index set.
-/
namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {κ ν τ L : Cardinal.{u}} {a : Point κ → Cardinal.{u}}

/-- A normal representation, with arbitrary repetitions in the sequence.
For a regular uncountable κ the cofinality of ν follows from the data. -/
def NormalRep (κ ν τ : Cardinal.{u}) : Prop :=
  τ.IsRegular ∧ ∃ (a : Point κ → Cardinal.{u}) (J : Ideal (Point κ)),
    (∀ i, (a i).IsRegular) ∧ (∀ i, κ < a i) ∧ (∀ i, a i < ν) ∧
    J.IsProper ∧ IsNormalIdeal J ∧ (∀ ρ < ν, J.Eventually (fun i => ρ < a i)) ∧
    HasTrueCofinality (frame a J) (length τ)

noncomputable def normalPP (κ ν : Cardinal.{u}) : Cardinal.{u} :=
  sSup {τ | NormalRep κ ν τ}

/-- Keep one coordinate for each label; record the map explicitly
so that supports in the smaller product can be pulled back. -/
theorem tcf_thin {I : Type u} {b : I → Cardinal.{u}} {J : Ideal I}
    (hr : ∀ i, (b i).IsRegular) (hp : ∀ i, #I < b i)
    (hj : J.IsProper) (ht : τ.IsRegular) (h : HasTrueCofinality (frame b J) (length τ)) :
    ∃ (A : Set I) (p : I → A), Function.Injective (fun i : A => b i.val) ∧
      (∀ i, b i = b (p i).val) ∧
      HasTrueCofinality (frame (fun i : A => b i.val) (J.pushforward p)) (length τ) := by
  obtain ⟨A,_,hin,hA⟩ :=
    (show SurjOn b univ (b '' univ) from Subset.rfl).exists_subset_injOn_image_eq
  have hh (i : I) : ∃ j : A, b i = b j.val := by
    obtain ⟨j,hj,hij⟩ := (show b i ∈ b '' A from hA.symm ▸ mem_image_of_mem b (mem_univ i))
    exact ⟨⟨j,hj⟩,hij.symm⟩
  choose p hp' using hh
  exact ⟨A,p,fun i j he => Subtype.ext (hin i.property j.property he),hp',
    tcf_pushforward_of_small_fibres (b := fun i : A => b i.val) p hp'
      (fun i => hr _) (fun _ => (mk_subtype_le _).trans_lt (hp _)) hj ht h⟩

theorem NormalRep.gamma (h : NormalRep κ ν τ) (hk : κ.IsRegular) (hu : ℵ₀ < κ) :
    GammaRep ν κ κ τ := by
  obtain ⟨ht,a,J,hr,hp,ha,hj,hn,he,htcf⟩ := h
  obtain ⟨A,p,hin,heq,h'⟩ := tcf_thin hr (fun i => (mk_ord_toType _).trans_lt (hp i)) hj ht htcf
  refine ⟨ht,A,fun i => a i.val,J.pushforward p,
    (mk_set_le _).trans_eq (mk_ord_toType _),hin,fun i => hr _,fun i => ha _,
    hj.pushforward p,complete_pushforward (hn.complete hk hu) p,?_,h'⟩
  intro ρ hρ
  exact J.eventually_mono (he ρ hρ) fun i hi => hi.trans_eq (heq i)

theorem NormalRep.cof_eq (h : NormalRep κ ν τ) (hk : κ.IsRegular) (hu : ℵ₀ < κ) :
    ν.ord.cof = κ :=
  let b := (h.gamma hk hu).cof_bounds
  b.2.antisymm b.1

theorem NormalRep.le_pp (h : NormalRep κ ν τ) (hk : κ.IsRegular) (hu : ℵ₀ < κ)
    (hν : κ < ν) : τ ≤ normalPP κ ν :=
  le_csSup (s := {ρ | NormalRep κ ν ρ}) ⟨ν ^ κ,fun _ h' =>
    (NormalRep.gamma h' hk hu).upper (hu.trans hν).ne_bot⟩ h

/-- Cut off a proper positive piece of this very sequence. We may
alter the sequence off that piece, but not replace κ by its subtype
or assume that normality transfers through the label map. -/
theorem NormalPossible.extract (h : NormalPossible a τ)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, κ < a i)
    (hl : ∀ i, a i ≤ L) (hlt : L < τ) :
    ∃ ν, κ < ν ∧ ν ≤ L ∧ NormalRep κ ν τ := by
  classical
  obtain ⟨ht,J,hj,hn,htcf⟩ := h
  obtain ⟨A,p,hin,heq,h'⟩ := tcf_thin hr (fun i => (mk_ord_toType _).trans_lt (hp i)) hj ht htcf
  let b (j : A) := a j.val
  have hr' (j : A) : (b j).IsRegular := hr _
  obtain ⟨s⟩ := strict_scale_of_tcf hr' h' ht
  obtain ⟨ν,hν,hL,T,_,hT,hb,he⟩ :=
    extract_gamma_support hr' hin (fun _ => hp _) (fun _ => hl _) (hj.pushforward p)
      (S := univ) ((J.pushforward p).eventually_of_forall fun _ => trivial) hlt ht s
  let S := p ⁻¹' T
  have hs : ¬ J.Small (· ∈ S) := hT
  have hv : (J.localize (· ∈ S)).IsProper := (J.localize_isProper_iff (· ∈ S)).mpr hs
  obtain ⟨i₀,hi₀⟩ : S.Nonempty := nonempty_iff_ne_empty.mpr fun he =>
    hs (he.symm ▸ J.empty_small)
  let q (i : Point κ) := if i ∈ S then i else i₀
  have hq (i) : q i ∈ S := by unfold q; split <;> assumption
  obtain ⟨s₀⟩ := strict_scale_of_tcf hr htcf ht
  have hu := tcf_of_scale a ht ((s₀.withLargerIdeal _ (J.le_localize (· ∈ S))).toScale hv)
  have he' : (J.localize (· ∈ S)).Eventually fun i => a i = a (q i) := by
    apply J.subset_small J.empty_small
    intro i hi
    exact hi.1 (by simp [q, show i ∈ S from hi.2])
  refine ⟨ν,hν,hL,ht,a ∘ q,J.localize (· ∈ S),fun i => hr _,fun i => hp _,
    fun i => (heq _).trans_lt (hb _ (hq i)),hv,hn.localize S,?_,
    tcf_of_eventual_eq hr (fun i => hr (q i)) hv ht he' hu⟩
  intro ρ hρ
  apply J.subset_small (show J.Small (· ∈ (p ⁻¹' {j | b j ≤ ρ})) from he ρ hρ)
  intro i hi
  have hle : a (q i) ≤ ρ := le_of_not_gt hi.1
  exact (heq i).symm.trans_le (by simpa [q, show i ∈ S from hi.2] using hle)

/-- The union of the normal spectra of all nonempty sets of at most κ
regulars in (κ,L]. An enumeration may have repetitions. -/
def NormalSpectrum (κ L : Cardinal.{u}) : Set Cardinal.{u} :=
  {τ | ∃ (I : Type u) (b : I → Cardinal.{u}), Nonempty I ∧ #I ≤ κ ∧ Function.Injective b ∧
    (∀ i, (b i).IsRegular) ∧ (∀ i, κ < b i) ∧ (∀ i, b i ≤ L) ∧
    τ ∈ NormalSpectrumOn b (univ : Set (Point κ → I))}

def NormalValues (κ L : Cardinal.{u}) : Set Cardinal.{u} :=
  {r | ∃ ν, κ < ν ∧ ν ≤ L ∧ ν.ord.cof = κ ∧ r = normalPP κ ν}

theorem mem_normalSpectrum_iff : τ ∈ NormalSpectrum κ L ↔
    ∃ a : Point κ → Cardinal.{u}, (∀ i, (a i).IsRegular) ∧ (∀ i, κ < a i) ∧
      (∀ i, a i ≤ L) ∧ NormalPossible a τ := by
  constructor
  · rintro ⟨I,b,_,_,_,hr,hp,hl,p,_,h⟩
    exact ⟨b ∘ p,fun _ => hr _,fun _ => hp _,fun _ => hl _,h⟩
  rintro ⟨a,hr,hp,hl,ht,J,hj,hn,h⟩
  obtain ⟨A,p,hin,heq,_⟩ := tcf_thin hr (fun i => (mk_ord_toType _).trans_lt (hp i)) hj ht h
  have he : Nonempty (Point κ) := by
    by_contra! he
    exact hj (J.subset_small J.empty_small fun i _ => isEmptyElim i)
  refine ⟨A,fun i => a i.val,he.map p,(mk_set_le _).trans_eq (mk_ord_toType _),
    hin,fun _ => hr _,fun _ => hp _,fun _ => hl _,p,mem_univ _,ht,J,hj,hn,?_⟩
  exact tcf_of_eventual_eq hr (fun _ => hr _) hj ht (J.eventually_of_forall heq) h

theorem normalSpectrum_bdd (κ L : Cardinal.{u}) : BddAbove (NormalSpectrum κ L) := by
  refine ⟨L ^ κ,?_⟩
  intro τ ht
  obtain ⟨a,_,_,ha,_,J,_,_,h⟩ := mem_normalSpectrum_iff.mp ht
  have hu := h.cardinal_le_of_cofinalFamily (fun x : Section a => x)
    (fun g => ⟨g,(frame a J).eventuallyLe_refl g⟩)
  calc
    τ ≤ #(Section a) := (mk_length_level τ).symm.trans_le hu
    _ = Cardinal.prod (fun i => #(Point (a i))) := mk_pi _
    _ ≤ Cardinal.prod (fun _ : Point κ => L) := Cardinal.prod_le_prod _ _ fun i =>
      (mk_ord_toType _).trans_le (ha i)
    _ = L ^ #(Point κ) := prod_const' _ _
    _ = L ^ κ := by rw [show #(Point κ) = κ from mk_ord_toType _]

theorem normalSpectrum_base (hk : κ.IsRegular) (hu : ℵ₀ < κ) (hl : κ < L) :
    L ≤ sSup (NormalSpectrum κ L) := by
  by_contra! h
  let ξ := max κ (sSup (NormalSpectrum κ L))
  have hk' : κ < Order.succ ξ := Order.lt_succ_of_le (le_max_left _ _)
  have hr := isRegular_succ (hu.le.trans (show κ ≤ ξ from le_max_left _ _))
  have hm : Order.succ ξ ∈ NormalSpectrum κ L :=
    mem_normalSpectrum_iff.mpr ⟨fun _ => Order.succ ξ,fun _ => hr,fun _ => hk',
      fun _ => Order.succ_le_of_lt (max_lt hl h),hr,_,pointNS_proper hk hu,pointNS_normal hk hu,
      constant_tcf hr ((mk_ord_toType _).trans_lt hk') (pointNS_proper hk hu)⟩
  exact (Order.lt_succ_of_le (show sSup (NormalSpectrum κ L) ≤ ξ from le_max_right _ _)).not_ge
    (le_csSup (normalSpectrum_bdd κ L) hm)

/-- Eisworth, Theorem 2 (2) = (3). -/
theorem normalSpectrum_eq (hk : κ.IsRegular) (hu : ℵ₀ < κ) (hl : κ < L) :
    sSup (NormalSpectrum κ L) = L + sSup (NormalValues κ L) := by
  have hub : sSup (NormalSpectrum κ L) ∈ upperBounds (NormalValues κ L) := by
    rintro _ ⟨ν,_,hv,_,rfl⟩
    apply csSup_le' (s := {τ | NormalRep κ ν τ})
    rintro τ ⟨ht,a,J,hr,hp,ha,hj,hn,_,h⟩
    exact le_csSup (normalSpectrum_bdd κ L) (mem_normalSpectrum_iff.mpr
      ⟨a,hr,hp,fun i => (ha i).le.trans hv,ht,J,hj,hn,h⟩)
  rw [add_eq_max (hu.trans hl).le]
  refine le_antisymm (csSup_le' ?_) (max_le (normalSpectrum_base hk hu hl) (csSup_le' hub))
  intro τ h
  rcases le_or_gt τ L with h'|h'
  · exact h'.trans (le_max_left _ _)
  obtain ⟨a,hr,hp,ha,ht⟩ := mem_normalSpectrum_iff.mp h
  obtain ⟨ν,hν,hv,hτ⟩ := ht.extract hr hp ha h'
  exact (hτ.le_pp hk hu hν).trans ((le_csSup ⟨_,hub⟩
    ⟨ν,hν,hv,hτ.cof_eq hk hu,rfl⟩).trans (le_max_right _ _))

end InfinitaryCombinatorics.PCF
