import InfinitaryCombinatorics.StrongGuessing.FamilyWidth

/-! # The whole sequence of families in L

The codomain in L is its own double power set. Transitivity is used
twice on a graph value, once for a family and once for its members.
-/

noncomputable section
namespace InfinitaryCombinatorics.Constructible
open Set Cardinal Ordinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal
open YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Jensen.Square
universe u v

open YesMetaZFC.Model.SmallGraph InfinitaryCombinatorics.DoddJensen
namespace Universe
variable {θ α : Ordinal.{u}} {κ : Cardinal.{u}} {d : θ.ToType → Set (Set θ.ToType)}


theorem entry_absolute (x y F : L.{u}.Domain) :
    Rd_entry_d x y F ↔ Rd_entry_d x.val y.val F.val (M := V) := by
  let ρ := ((⟨fun _ => F,fun _ => F⟩ : Env L 1).push y).push x
  exact (rd_entry0_sat_l innerZF.1 ρ .newest (.bound 1) (.bound 2)).symm.trans
    ((l_model_delta_l (ZF.models_kpi_l zf) (rd_entry0_delta_l ..) ρ).trans
      (rd_entry0_sat_l zf.1 _ .newest (.bound 1) (.bound 2)))

theorem outer_family_graph {D P F : L.{u}.Domain} (g : inner.FamilyGraph d D P F) :
    D.val = familySequence d := by
  apply zf.1.eq_of_same_members
  intro z
  change V.mem z D.val ↔ V.mem z
    (collect fun i : θ.ToType => pair (ordinals.point i) (family (d i)))
  erw [full,mem_collect]
  constructor
  · rintro ⟨p,m,rfl⟩
    obtain ⟨x,xk,A,_,k⟩ := g.fn.1 p m
    obtain ⟨i,rfl⟩ := inner.points xk
    have e : Rd_entry_d (inner.point i) A D := ⟨p,k,m⟩
    have b := (inner_family_code A _).mp ⟨g.sub e,g.read i A e⟩
    have q := (l_kpair_iff_l (ZF.models_kpi_l zf) p _ _).mp k
    rw [b] at q
    exact ⟨i,kpair_unique_l V zf.1 q (pair_spec _ _)⟩
  rintro ⟨i,rfl⟩
  obtain ⟨A,e⟩ := g.get i
  have b := (inner_family_code A _).mp ⟨g.sub e,g.read i A e⟩
  obtain ⟨p,k,m⟩ := e
  have q := (l_kpair_iff_l (ZF.models_kpi_l zf) p _ _).mp k
  rw [b] at q
  exact ⟨p,m,kpair_unique_l V zf.1 q (pair_spec _ _)⟩

theorem inner_family_graph {D : L.{u}.Domain} (eq : D.val = familySequence d) :
    ∃ P F, inner.FamilyGraph d D P F := by
  obtain ⟨P,pow⟩ := ZF.exists_powerSet innerZF (inner.val θ)
  obtain ⟨F,fam⟩ := ZF.exists_powerSet innerZF P
  obtain ⟨_,_,g⟩ := family_graph d
  have up {x y : L.{u}.Domain} (e : Rd_entry_d x y D) :
      Rd_entry_d x.val y.val (familySequence d) := eq ▸ (entry_absolute _ _ _).mp e
  have get (p : L.{u}.Domain) (m : L.mem p D) :
      ∃ x, L.mem x (inner.val θ) ∧ ∃ y, L.mem y F ∧ KPair_d L p x y := by
    have mp : V.mem p.val (familySequence d) := eq ▸ (show V.mem p.val D.val from m)
    obtain ⟨x,xk,A,_,k⟩ := g.fn.1 _ mp
    obtain ⟨i,rfl⟩ := ordinals.points xk
    let y : L.{u}.Domain := ⟨A,(components p.property k).2⟩
    have sub := g.sub (show Rd_entry_d (ordinals.point i) A (familySequence d) from ⟨p.val,k,mp⟩)
    have s := (inner_family_at θ y).mpr sub
    exact ⟨inner.point i,inner.point_mem i,y,(fam _).mpr (fun _ n => (pow _).mpr (s _ n)),
      (l_kpair_iff_l (ZF.models_kpi_l zf) _ _ _).mpr k⟩
  refine ⟨P,F,pow,fam,⟨get,?_,?_⟩,?_⟩
  · intro x m
    obtain ⟨i,rfl⟩ := inner.points m
    obtain ⟨_,p,k,mp⟩ := g.get i
    obtain ⟨z,zd,t⟩ := (full D p).mp (by rwa [eq])
    obtain ⟨a,_,y,yf,q⟩ := get _ zd
    have k' := (l_kpair_iff_l (ZF.models_kpi_l zf) _ _ _).mp q
    rw [t] at k'
    have ax : a = inner.point i := Subtype.ext (kpair_injective_l V k' k).1
    subst a
    exact ⟨y,yf,z,q,zd⟩
  · exact fun _ _ _ _ _ _ e f => Subtype.ext (Transitions.value_unique g.fn (up e) (up f))
  intro i y e
  exact (inner_family_row θ y).trans (g.read i y.val (up e))

theorem inner_families_iff (d : θ.ToType → Set (Set θ.ToType)) :
    inner.HasFamilies d ↔ L_d (M := V) (familySequence d) := by
  constructor
  · rintro ⟨D,_,_,g⟩
    exact outer_family_graph g ▸ D.property
  intro h
  let D : L.{u}.Domain := ⟨familySequence d,h⟩
  exact ⟨D,inner_family_graph (D := D) (d := d) rfl⟩

end Universe

end InfinitaryCombinatorics.Constructible
