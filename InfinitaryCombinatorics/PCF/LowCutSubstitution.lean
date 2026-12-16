import InfinitaryCombinatorics.PCF.LowCutAssembly

/-!
# Readout and support of the same lowered product
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {f : ℕ → Point δ} {b : ℕ → Cardinal.{u}} {m n R : ℕ}
  {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {v : Point δ → ℕ → Point δ → Cardinal.{u}} {H : Point δ → Point δ → ℕ}
  {h : Point δ → ℕ}

theorem LowCutAssembly.bound (z : LowCutAssembly k S i R e x v H q)
    (h : Point δ → ℕ) (l) :
    (cutSubstitute v H q h l).IsRegular ∧ cutSubstitute v H q h l < k l :=
  (z.layers (q l) (z.addr l)).bound (h (q l)) l

theorem LowCutAssembly.split (z : LowCutAssembly k S i R e x v H q)
    (hj : K.IsProper) (he : ((Ideal.finiteSet ℕ).pushforward e).Le K) :
    SplitLaw K (innerCutLaw x) (range e) q :=
  ⟨hj,he _ ((Ideal.finiteSet ℕ).eventually_of_forall mem_range_self),
   fun _ _ => Ideal.finiteSet_isProper.pushforward _,
   fun j hj => (innerCutLaw x j).eventually_mono (z.cells j hj) fun _ h => h.1⟩

theorem LowCutAssembly.inner (z : LowCutAssembly k S i R e x v H q)
    (h : Point δ → ℕ) (j) (hj : j ∈ range e) :
    HasTrueCofinality (frame (cutSubstitute v H q h) (innerCutLaw x j))
      (length (horizontalRow k (aboveSlot R (h j) j) j)) := by
  have p := z.layers j hj
  have hr (l) := (p.bound (h j) l).1
  have hp : (innerCutLaw x j).IsProper := Ideal.finiteSet_isProper.pushforward _
  have ht := p.read (h j)
  apply tcf_of_eventual_eq hr (fun l => (z.bound h l).1) hp (true_length_regular hr hp ht) _ ht
  exact (innerCutLaw x j).eventually_mono (z.cells j hj) fun l hl =>
    congrArg (fun r => cutProfile (v r) (H r) (h r) l) hl.1.symm

theorem LowCutAssembly.support (z : LowCutAssembly k S i R e x v H q)
    (he : ((Ideal.finiteSet ℕ).pushforward e).Le K) :
    (K.fubini (innerCutLaw x)).Eventually ((S ∩ Iio i) \ range e : Set (Point δ)) ∧
    ∀ l < i, (K.fubini (innerCutLaw x)).Eventually fun j => l < j := by
  have hr : K.Eventually (range e) :=
    he _ ((Ideal.finiteSet ℕ).eventually_of_forall mem_range_self)
  constructor
  · apply K.eventually_mono hr
    rintro _ ⟨m,rfl⟩
    have p := z.layers (e m) (mem_range_self m)
    have hs : (innerCutLaw x (e m)).Eventually (S ∩ Iio (e m) : Set (Point δ)) :=
      (Ideal.finiteSet ℕ).eventually_of_forall p.sites
    exact (innerCutLaw x (e m)).eventually_mono ((innerCutLaw x (e m)).eventually_and hs
      (z.cells _ (mem_range_self m))) fun _ h =>
        ⟨⟨h.1.1,lt_trans h.1.2 (z.outer m)⟩,h.2.2⟩
  exact fun l hl => K.eventually_mono (K.eventually_and hr (he _ (z.cofinal l hl)))
    fun j h => (z.layers j h.1).finalSeg l h.2

end InfinitaryCombinatorics.PCF
