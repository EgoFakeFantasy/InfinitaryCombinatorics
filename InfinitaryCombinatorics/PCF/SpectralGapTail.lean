import InfinitaryCombinatorics.PCF.SpectralRouteTail
import InfinitaryCombinatorics.PCF.TransitiveGenerators

/-!
# Reading the smallest progressive fibre separately

The lowest possible value is the successor of the index cardinal.
One constant code reads every coordinate at that value.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
    {R : X → X → Prop} {C : X → Set X} {S T H : Set I} {μ ν θ δ : Cardinal.{u}}
    {G : X → Set I}


/-- A higher label is a genuine label on the strict tail. -/
theorem possible_off_first_fiber (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #I < a i) (hd : δ.IsRegular) (eq : δ = Order.succ #I)
    (p : Possible a θ) (high : δ < θ) :
    Possible (fun i : {i // δ < a i} => a i.val) θ := by
  let A : Set I := {i | a i = δ}
  have sm : (belowIdeal a θ).Small (· ∈ A) :=
    below_mono a (Order.succ_le_of_lt high) _ (first_fiber hr hp hd eq).small
  obtain ⟨V,hv,h⟩ := p.2
  apply (possible_restrict_iff hr {i | δ < a i}).mpr
  refine ⟨V,hv,fun bad => hv.isProper ?_,h⟩
  apply V.subset_small (V.union_small bad (positive_threshold a hv h le_rfl _ sm))
  intro i _
  exact (((eq.trans_le (Order.succ_le_of_lt (hp i))).lt_or_eq).imp id Eq.symm)

/-- Assemble a single common read on the full product, with no
successor-sized gap required above the index cardinal. -/
theorem SeparatedRanks.read_progressive (sep : SeparatedRanks b)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) (hi : ℵ₀ ≤ #I)
    (inj : Function.Injective b) (hb : ∀ x, Possible a (b x))
    (gt : ∀ x, Generates a (b x) (G x)) :
    ∃ v : ∀ x, Point (b x) → Section a, ∀ w : Section a, ∃ c : Section a,
      (∀ i, w i < c i) ∧ ∀ x, ∃ p,
        ((belowIdeal a (b x)).localize (· ∈ (G x))).Eventually fun i => v x p i = c i := by
  classical
  let δ := Order.succ #I
  have hd : δ.IsRegular := isRegular_succ hi
  have ge (i) : δ ≤ a i := Order.succ_le_of_lt (hp i)
  let S := {i | δ < a i}
  let Y := {x | δ < b x}
  let d (x : Y) := b x.val
  let j : S → I := Subtype.val
  let f (x : Y) : Set S := j ⁻¹' G x.val
  have ps (i : S) : #S < a i.val := (mk_set_le S).trans_lt (hp _)
  have r (x : Y) : Possible (a ∘ j) (d x) :=
    possible_off_first_fiber hr hp hd rfl (hb x.val) x.property
  have gen (x : Y) : Generates (a ∘ j) (d x) (f x) := (gt _).comap j hr ps
  have sd : SeparatedRanks d := by
    intro θ h
    obtain ⟨ρ,k,g⟩ := sep _ h
    exact ⟨ρ,k,fun x => g x.val⟩
  obtain ⟨e,read⟩ := sd.read (fun _ => hr _) hd ((mk_set_le S).trans_lt (Order.lt_succ _))
    (fun i => i.property) (fun _ _ h => Subtype.ext (inj h)) r gen
  let send {α β : Cardinal.{u}} (h : α = β) (p : Point α) : Point β := h ▸ p
  have move {α β : Cardinal.{u}} (h : α = β) (p : Point α) (q : Point β) :
      send h p < q → p < send h.symm q := by subst β; exact id
  have merge {α β γ : Cardinal.{u}} (h : α = β) (k : α = γ) (p : Point α) :
      send (h.symm.trans k) (send h p) = send k p := by subst β; subst γ; rfl
  let zero : Section a := fun i => Ordinal.ToType.mk ⟨0,(hr i).ord_pos⟩
  let v (x : X) (p : Point (b x)) (i : I) : Point (a i) :=
    if h : i ∈ S ∧ x ∈ Y then e ⟨x,h.2⟩ p ⟨i,h.1⟩
    else if h' : b x = a i then (send h' p) else zero i
  refine ⟨v,fun w => ?_⟩
  obtain ⟨c,hc,code⟩ := read (fun i => w i.val)
  let z : Point δ := Ordinal.ToType.mk ⟨0,hd.ord_pos⟩
  let u (i : I) : Point δ := if h : a i = δ then send h (w i) else z
  obtain ⟨t,ht⟩ := strict_bound hd (Order.lt_succ _) u
  let q (i : I) : Point (a i) :=
    if h : i ∈ S then c ⟨i,h⟩ else send ((ge i).eq_of_not_lt h) t
  refine ⟨q,fun i => ?_,fun x => ?_⟩
  · by_cases h : i ∈ S
    · simpa only [q,dif_pos h] using hc ⟨i,h⟩
    have eq := (ge i).eq_of_not_lt h
    have k := ht i
    dsimp [u] at k
    rw [dif_pos eq.symm] at k
    dsimp [q]
    rw [dif_neg h]
    exact move eq.symm (w i) t k
  by_cases h : x ∈ Y
  · obtain ⟨p,k⟩ := code ⟨x,h⟩
    refine ⟨p,?_⟩
    have low := below_mono a (Order.succ_le_of_lt (show δ < b x from h)) _
      (first_fiber hr hp hd rfl).small
    have eq := (below_image_iff (τ := d ⟨x,h⟩) j hr ps
      {i | e ⟨x,h⟩ p i ≠ c i ∧ i ∈ f ⟨x,h⟩}).mpr k
    apply (belowIdeal a _).subset_small ((belowIdeal a _).union_small low eq)
    rintro i ⟨bad,hit⟩
    by_cases m : i ∈ S
    · right
      refine ⟨⟨i,m⟩,⟨?_,hit⟩,rfl⟩
      simpa only [v,q,dif_pos (show i ∈ S ∧ x ∈ Y from ⟨m,h⟩),dif_pos m] using bad
    exact Or.inl ((ge i).eq_of_not_lt m).symm
  obtain ⟨i,k⟩ := (hb x).lower hr
  have eq := ((ge i).trans k).eq_of_not_lt h
  refine ⟨send eq t,?_⟩
  apply (belowIdeal a _).subset_small (belowIdeal a _).empty_small
  rintro j ⟨bad,hit⟩
  apply bad
  have e' := (ge j).antisymm ((gt x).le hr hit |>.trans_eq eq.symm)
  have off : j ∉ S := e'.not_lt
  dsimp [q,v]
  rw [dif_neg (fun k => h k.2),dif_pos (eq.symm.trans e'),dif_neg off]
  exact merge eq e' t

end InfinitaryCombinatorics.PCF
