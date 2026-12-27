import Formalizations.MeetingMAD.PrefixGeometry
import Formalizations.MeetingMAD.Square

namespace Formalizations.MeetingMAD

open Set

def widths (r e : List ℕ) : List ℕ := List.zipWith (· + ·) r e

theorem widths_nil (e : List ℕ) : widths [] e = [] := rfl

theorem widths_cons (r e : ℕ) (rs es : List ℕ) :
    widths (r::rs) (e::es) = (r+e)::widths rs es := rfl

theorem widths_length {r e : List ℕ} (hlen : r.length = e.length) :
    (widths r e).length = r.length := by
  simp [widths,List.length_zipWith,hlen]

theorem SignatureLE.take_length {A B : List ℕ} (h : SignatureLE A B) :
    A.length ≤ B.length := by
  induction A generalizing B with
  | nil => simp
  | cons a A ih =>
    cases B with
    | nil => exact False.elim h
    | cons b B => simpa using ih h.2

theorem SignatureLE.refl (A : List ℕ) : SignatureLE A A := by
  induction A with
  | nil => trivial
  | cons a A ih => exact ⟨le_rfl,ih⟩

theorem SignatureLE.trans {A B C : List ℕ} (hAB : SignatureLE A B) (hBC : SignatureLE B C) :
    SignatureLE A C := by
  induction A generalizing B C with
  | nil => trivial
  | cons a A ih =>
    cases B with
    | nil => exact False.elim hAB
    | cons b B =>
      cases C with
      | nil => exact False.elim hBC
      | cons c C => exact ⟨hAB.1.trans hBC.1,ih hAB.2 hBC.2⟩

theorem PartsSizes.fits_widths {r e : List ℕ} {pools : BoxTuple}
    (hlen : r.length = e.length) (hp : PartsSizes (widths r e) pools) :
    Fits r pools := by
  induction r generalizing e pools with
  | nil => cases pools <;> simp [widths,PartsSizes,Fits] at *
  | cons a r ih =>
    cases e with
    | nil => simp at hlen
    | cons b e =>
      cases pools with
      | nil => exact False.elim hp
      | cons X pools =>
        exact ⟨by have hc : X.card = a+b := hp.1; rw [hc]; omega,ih (by simpa using hlen) hp.2⟩

theorem choose_subpools_general {lo hi : List ℕ} {pools : BoxTuple}
    (hlen : lo.length = hi.length) (hle : SignatureLE lo hi)
    (hp : PartsSizes hi pools) :
    ∃ U, PartsSizes lo U ∧ PartsSubset U pools := by
  induction lo generalizing hi pools with
  | nil =>
    cases hi with
    | nil => cases pools with
      | nil => exact ⟨[],trivial,trivial⟩
      | cons X pools => exact False.elim hp
    | cons h hi => simp at hlen
  | cons l lo ih =>
    cases hi with
    | nil => exact False.elim hle
    | cons h hi =>
      cases pools with
      | nil => exact False.elim hp
      | cons X pools =>
        obtain ⟨Y,hY,hYc⟩ := Finset.exists_subset_card_eq (show l ≤ X.card by rw [hp.1]; exact hle.1)
        obtain ⟨U,hU,hsub⟩ := ih (by simpa using hlen) hle.2 hp.2
        exact ⟨Y::U,⟨hYc,hU⟩,⟨hY,hsub⟩⟩

theorem widths_le {r e f : List ℕ} (hlen : r.length = e.length)
    (h : SignatureLE e f) : SignatureLE (widths r e) (widths r f) := by
  induction r generalizing e f with
  | nil => trivial
  | cons a r ih =>
    cases e with
    | nil => simp at hlen
    | cons b e =>
      cases f with
      | nil => exact False.elim h
      | cons c f => exact ⟨by change a+b ≤ a+c; exact Nat.add_le_add_left h.1 a,ih (by simpa using hlen) h.2⟩

theorem widths_cancel {r e f : List ℕ} (he : r.length = e.length)
    (hf : r.length ≤ f.length)
    (h : SignatureLE (widths r e) (widths r f)) : SignatureLE e f := by
  induction r generalizing e f with
  | nil =>
    cases e with
    | nil => trivial
    | cons b e => simp at he
  | cons a r ih =>
    cases e with
    | nil => simp at he
    | cons b e =>
      cases f with
      | nil => simp at hf
      | cons c f => exact ⟨by have hc : a+b ≤ a+c := h.1; omega,ih (by simpa using he) (by simpa using hf) h.2⟩

/-- The exact projected pool widths are lower arity plus the higher-level
excess, not lower arity plus an arbitrary additional reserve. -/
theorem projectedPools_sizes {lo hi e : List ℕ} {pools : BoxTuple}
    (hle : SignatureLE lo hi) (hlen : hi.length = e.length)
    (hp : PartsSizes (widths hi e) pools) :
    PartsSizes (widths lo e) (projectedPools lo hi pools) := by
  induction lo generalizing hi e pools with
  | nil => trivial
  | cons r lo ih =>
    cases hi with
    | nil => exact False.elim hle
    | cons s hi =>
      cases e with
      | nil => simp at hlen
      | cons q e =>
        cases pools with
        | nil => exact False.elim hp
        | cons X pools =>
          have hp' : X.card = s+q ∧ PartsSizes (widths hi e) pools := hp
          have hcard := (takePart_spec X (r+(X.card-s)) (by have := hle.1; omega)).2
          refine ⟨?_,ih hle.2 (by simpa using hlen) hp'.2⟩
          change (takePart X (r+(X.card-s))).card = r+q
          rw [hcard,hp'.1]
          omega

theorem PartsSubset.sizes_le {lo hi : List ℕ} {A B : BoxTuple}
    (hA : PartsSizes lo A) (hB : PartsSizes hi B) (hsub : PartsSubset A B) :
    SignatureLE lo hi := by
  induction lo generalizing hi A B with
  | nil => trivial
  | cons a lo ih =>
    cases hi with
    | nil =>
      cases A with
      | nil => exact False.elim hA
      | cons X A =>
        cases B with
        | nil => exact False.elim hsub
        | cons Y B => exact False.elim hB
    | cons b hi =>
      cases A with
      | nil => exact False.elim hA
      | cons X A =>
        cases B with
        | nil => exact False.elim hB
        | cons Y B =>
          exact ⟨by rw [← hA.1,← hB.1]; exact Finset.card_le_card hsub.1,
            ih hA.2 hB.2 hsub.2⟩

/-- Containment of every full box tuple implies containment of the pools,
provided the selected arities are positive. -/
theorem complete_pools_subset_general {ks : List ℕ} {pools U : BoxTuple}
    (hpos : ∀ k ∈ ks, 0 < k) (hfit : Fits ks pools) (hU : U.length = ks.length)
    (h : ∀ t, BoxMember ks pools t → PartsSubset t U) :
    PartsSubset pools U := by
  induction ks generalizing pools U with
  | nil =>
    cases U with
    | nil => cases pools <;> simp [Fits,PartsSubset] at *
    | cons Y U => simp at hU
  | cons k ks ih =>
    cases pools with
    | nil => exact False.elim hfit
    | cons X pools =>
      cases U with
      | nil => simp at hU
      | cons Y U =>
        have hk : 0 < k := hpos k (by simp)
        obtain ⟨tail,htail⟩ := hfit.2.exists_tuple
        have hXY : X ⊆ Y := by
          intro x hx
          have hcard := Finset.card_erase_add_one hx
          obtain ⟨C,hC,hCc⟩ := Finset.exists_subset_card_eq
            (show k-1 ≤ (X.erase x).card by have := hfit.1; omega)
          let T := insert x C
          have hn : x ∉ C := fun hh => Finset.notMem_erase _ _ (hC hh)
          have hTc : T.card = k := by
            change (insert x C).card = k
            rw [Finset.card_insert_of_notMem hn,hCc]
            omega
          have hTX : T ⊆ X := Finset.insert_subset hx (hC.trans (Finset.erase_subset _ _))
          exact (h (T::tail) ⟨⟨hTc,htail.1⟩,⟨hTX,htail.2⟩⟩).1 (Finset.mem_insert_self _ _)
        obtain ⟨T,hTX,hTc⟩ := Finset.exists_subset_card_eq hfit.1
        exact ⟨hXY,ih (fun k hk => hpos k (by simp [hk])) hfit.2 (by simpa using hU)
          (fun t ht => (h (T::t) ⟨⟨hTc,ht.1⟩,⟨hTX,ht.2⟩⟩).2)⟩

/-- Abstract complete deterministic prefix level, with literal actual
extensions in the input family. -/
def PrefixLevel (r e : List ℕ) (A : Set BoxTuple) : Prop :=
  ∃ pools, PartsSizes (widths r e) pools ∧
    ∀ t, BoxMember r pools t → ∃ leaf ∈ A, PrefixMatch t leaf

theorem PrefixLevel.mono {r e A B} (h : PrefixLevel r e A) (hAB : A ⊆ B) :
    PrefixLevel r e B := by
  obtain ⟨p,hp,h⟩ := h
  exact ⟨p,hp,fun t ht => by obtain ⟨leaf,hl,hm⟩ := h t ht; exact ⟨leaf,hAB hl,hm⟩⟩

/-- Downward consistency follows from the numerical monotonicities of
arity and excess. -/
theorem prefixLevel_downward {lo hi el eh : List ℕ} (hle : SignatureLE lo hi)
    (hsl : SignatureLE el eh) (hl : lo.length = el.length) (hh : hi.length = eh.length)
    {A : Set BoxTuple} (h : PrefixLevel hi eh A) : PrefixLevel lo el A := by
  obtain ⟨pools,hp,hcl⟩ := h
  have hpProj := projectedPools_sizes hle hh hp
  have hlen : (widths lo el).length = (widths lo eh).length := by
    rw [widths_length hl]
    have hE : lo.length ≤ eh.length := hle.take_length.trans (Nat.le_of_eq hh)
    simp [widths,List.length_zipWith,min_eq_left hE]
  obtain ⟨P,hP,hsub⟩ := choose_subpools_general hlen (widths_le hl hsl) hpProj
  refine ⟨P,hP,?_⟩
  intro t ht
  obtain ⟨u,hu,hm⟩ := (prefixBox_projection hle (PartsSizes.fits_widths hh hp) ht.1).1
    (ht.2.trans hsub)
  obtain ⟨leaf,hleaf,hmatch⟩ := hcl u hu
  exact ⟨leaf,hleaf,hm.trans hmatch⟩

/-- The converse holds for the nontrivial (positive-arity) deterministic
grammar: if every high full prefix box admits every lower level, then the
excess must be nondecreasing. -/
theorem prefixLevel_downward_requires_excess {lo hi el eh : List ℕ}
    (hle : SignatureLE lo hi) (hl : lo.length = el.length) (hh : hi.length = eh.length)
    (hpos : ∀ k ∈ lo, 0 < k)
    (hall : ∀ A : Set BoxTuple, PrefixLevel hi eh A → PrefixLevel lo el A) :
    SignatureLE el eh := by
  let pools : BoxTuple := (widths hi eh).map Finset.range
  have hp : PartsSizes (widths hi eh) pools := by
    have aux : ∀ ks : List ℕ, PartsSizes ks (ks.map Finset.range) := by
      intro ks
      induction ks with
      | nil => trivial
      | cons k ks ih => exact ⟨Finset.card_range _,ih⟩
    exact aux _
  let A : Set BoxTuple := {t | BoxMember hi pools t}
  have hHi : PrefixLevel hi eh A := ⟨pools,hp,fun t ht => ⟨t,ht,PrefixMatch.refl t⟩⟩
  obtain ⟨P,hP,hcl⟩ := hall A hHi
  have hprojSize := projectedPools_sizes hle hh hp
  have hlenP : (projectedPools lo hi pools).length = lo.length := by
    rw [← hprojSize.length_eq]
    have hE : lo.length ≤ eh.length := hle.take_length.trans (Nat.le_of_eq hh)
    simp [widths,List.length_zipWith,min_eq_left hE]
  have hsub : PartsSubset P (projectedPools lo hi pools) := by
    apply complete_pools_subset_general hpos (PartsSizes.fits_widths hl hP) hlenP
    intro t ht
    obtain ⟨leaf,hleaf,hm⟩ := hcl t ht
    exact (prefixBox_projection hle (PartsSizes.fits_widths hh hp) ht.1).2 ⟨leaf,hleaf,hm⟩
  exact widths_cancel hl (hle.take_length.trans (Nat.le_of_eq hh))
    (PartsSubset.sizes_le hP hprojSize hsub)

end Formalizations.MeetingMAD