import InfinitaryCombinatorics.PCF.SpectralRelayStep

/-!
# Local preservation of separation

Counting the lower part is legitimate even when global
progressivity of either label family is unavailable.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X Y Z : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {d : Y → Cardinal.{u}} {μ ν θ δ : Cardinal.{u}} {G : X → Set I} {C : Y → Set X}
  {T : Set I} {Λ D : Set Cardinal.{u}}

/-- Below a regular threshold there are few distinct separated ranks. -/
theorem SeparatedRanks.short (sp : SeparatedRanks b)
    (inj : Function.Injective b) (reg : θ.IsRegular) :
    #{x // b x < θ} < θ := by
  obtain ⟨ρ,lo,cap⟩ := sp θ reg
  let z : Point θ := Ordinal.ToType.mk ⟨ρ.ord,ord_lt_ord.mpr lo⟩
  let f (x : {x // b x < θ}) : Iic z :=
    ⟨Ordinal.ToType.mk ⟨(b x.val).ord,ord_lt_ord.mpr x.property⟩,
      Ordinal.ToType.mk.monotone (ord_le_ord.mpr (cap _ x.property))⟩
  have h' : ℵ₀ ≤ #(Point θ) := reg.aleph0_le.trans_eq (mk_ord_toType _).symm
  apply (mk_le_of_injective (f := f) _).trans_lt
    ((mk_Iic_lt z (by simp [Point]) h').trans_eq (mk_ord_toType _))
  intro x y e
  have p : (b x.val).ord = (b y.val).ord :=
    congrArg Subtype.val (Ordinal.ToType.mk.injective (congrArg Subtype.val e))
  exact Subtype.ext (inj (Cardinal.ord_injective p))

/-- It suffices to represent each new rank on one of its generators
to get an incident old rank no greater than it. -/
theorem SpectralRelay.short (h : SpectralRelay a b d C)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (inj : Function.Injective b) (sep : SeparatedRanks b)
    (light : LightIncidence b C) (ok : ∀ y, Possible a (d y))
    (reg : θ.IsRegular) : #{y // d y < θ} < θ := by
  let K := {x | b x < θ}
  have sub : {y | d y < θ} ⊆ ⋃ x : K, {y | x.val ∈ C y} := by
    intro y hy
    obtain ⟨T,g⟩ := progressive_generator hr hp (ok y)
    obtain ⟨_,U,hu,ht⟩ := ok y
    obtain ⟨x,hx,p⟩ := h y T ⟨U,hu,ultra_generator hr hp g hu ht,ht⟩
    have le := Order.lt_succ_iff.mp ((below_iff_onSupport hr).mp g.small _ p)
    exact mem_iUnion.mpr ⟨⟨x,le.trans_lt hy⟩,hx⟩
  exact (mk_le_mk_of_subset sub).trans_lt (mk_iUnion_le_sum_mk.trans_lt
    (sum_lt_of_isRegular reg (sep.short inj reg) fun x => (light x.val).trans x.property))

/-- Thus separation of the old family propagates to the new one. -/
theorem SpectralRelay.separated (h : SpectralRelay a b d C)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (inj : Function.Injective b) (sep : SeparatedRanks b)
    (light : LightIncidence b C) (ok : ∀ y, Possible a (d y)) : SeparatedRanks d := by
  intro θ reg
  let F (y : {y // d y < θ}) := d y.val
  refine ⟨⨆ y, F y,iSup_lt_of_lt_cof_ord ?_ (fun y => y.property),fun y hy => ?_⟩
  · rw [reg.cof_ord]
    exact h.short hr hp inj sep light ok reg
  exact le_ciSup (Cardinal.bddAbove_of_small (s := range F)) ⟨y,hy⟩

end InfinitaryCombinatorics.PCF
