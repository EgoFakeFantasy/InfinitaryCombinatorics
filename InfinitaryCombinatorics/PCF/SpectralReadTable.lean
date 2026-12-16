import InfinitaryCombinatorics.PCF.SpectralLocalRead
import InfinitaryCombinatorics.PCF.SpectralIncidence

/-!
# Simultaneous readers on a locally sparse family
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {G : X → Set I} {δ : Cardinal.{u}}

/-- Read any height of the construction on each individual row.
The starting bound can depend on the entire book of readers. -/
theorem LightIncidence.read (sp : LightIncidence a G)
    (hr : ∀ i, (a i).IsRegular) (hd : δ.IsRegular)
    (hi : #I < δ) (hp : ∀ i, δ < a i)
    (hb : ∀ x, Possible a (b x)) (hg : ∀ x, Generates a (b x) (G x)) :
    ∃ e : ∀ x, Point (b x) → Section a, ∀ v : Section a,
      ∃ c : Section a, (∀ i, v i < c i) ∧ ∀ x, ∃ z,
        ((belowIdeal a (b x)).localize (· ∈ (G x))).Eventually fun i => e x z i = c i := by
  classical
  have prog (i) := hi.trans (hp i)
  have high (x) : δ < b x := by
    obtain ⟨i,h⟩ := (hb x).lower hr
    exact (hp i).trans_le h
  let J (x) := (belowIdeal a (b x)).localize (· ∈ (G x))
  let s (x) : PointwiseStrictScale (frame a (J x)) (length (b x)) :=
    Classical.choice ((carries_iff hr prog (hb x).1 _).mpr (hg x).small)
  choose e F read using fun x => read_local_cut hd hi (hb x).1 (high x) (s x)
  choose f hf using fun r : Section a => sp.bound hr (fun x => F x r)
  refine ⟨e,fun v => ?_⟩
  obtain ⟨r,c,hc,cl⟩ := continuous_history hr hd hp
    (fun _ _ t i => max (v i) (f t i))
  have step (t : Point δ) (i : I) : max (v i) (f (r t) i) < c i := by
    letI := Cardinal.noMaxOrder hd.aleph0_le
    obtain ⟨u,hu⟩ := exists_gt t
    exact (cl t u hu i).trans ((hc i).lt u)
  obtain ⟨t⟩ := point_nonempty hd
  refine ⟨c,fun i => (le_max_left _ _).trans_lt (step t i),fun x => read x r c hc ?_⟩
  intro j
  exact (belowIdeal a (b x)).subset_small (belowIdeal a (b x)).empty_small
    fun i h => (h.1 ((hf (r j) x i h.2).trans ((le_max_right _ _).trans_lt (step j i)))).elim

/-- Select one representative per local equality class, independently of
the choice of history. -/
theorem spectral_selector (a : I → Cardinal.{u}) (J : Ideal I) :
    ∃ R : Section a → Section a,
      (∀ c, J.Eventually fun i => R c i = c i) ∧
      ∀ c d, (J.Eventually fun i => c i = d i) → R c = R d := by
  classical
  let P (c : Section a) := {f : Section a | J.Eventually fun i => f i = c i}
  have ne (c) : (P c).Nonempty := ⟨c,J.eventually_of_forall (fun _ => rfl)⟩
  refine ⟨fun c => (ne c).choose,fun c => (ne c).choose_spec,?_⟩
  intro c d h
  have he : P c = P d := by
    ext f
    constructor
    · intro hf
      exact J.eventually_mono (J.eventually_and hf h) fun _ t => t.1.trans t.2
    intro hf
    exact J.eventually_mono (J.eventually_and hf h) fun _ t => t.1.trans t.2.symm
  exact congrArg (fun p : {W : Set (Section a) // W.Nonempty} => p.property.choose)
    (show (⟨P c,ne c⟩ : {W : Set (Section a) // W.Nonempty}) = ⟨P d,ne d⟩ from Subtype.ext he)

end InfinitaryCombinatorics.PCF
