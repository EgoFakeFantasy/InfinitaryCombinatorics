import InfinitaryCombinatorics.Constructible.SmallSquare

/-! # The constructible graph of a native sequence

The ordinal coding restricts to L. Every function on the nonzero
limits, with values subsets of the height, has only one possible
outer graph. Constructibility is imposed on that entire graph. -/

noncomputable section
namespace InfinitaryCombinatorics.Constructible

open Set Cardinal Ordinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Jensen
open InfinitaryCombinatorics.Jensen.Square

universe u v

open YesMetaZFC.Model.SmallGraph

namespace Universe
variable {θ α β : Ordinal.{u}} {κ : Cardinal.{u}}

abbrev L := l_model_l (ZF.models_kpi_l zf.{u})

theorem zfl : L.{u}.Models ZFL := l_model_zfl_l zf

theorem innerZF : L.{u}.Models ZF := ⟨zfl.1,fun _ h => zfl.2 _ (.zf h)⟩

def inner : Ordinals.{u,u+1} L.{u} where
  zf := innerZF
  val α := ⟨ordinals.val α,l_ordinal_l (ZF.models_kpi_l zf) (ordinals.ordinal α)⟩
  members α x := by
    change V.mem x.val (ordinals.val α) ↔ _
    rw [ordinals.members]
    exact ⟨fun ⟨β,b,e⟩ => ⟨β,b,Subtype.ext e⟩,by rintro ⟨β,b,rfl⟩; exact ⟨β,b,rfl⟩⟩

theorem full (x : L.{u}.Domain) (y : V.{u}.Domain) :
    V.mem y x.val ↔ ∃ z : L.{u}.Domain, L.mem z x ∧ z.val = y :=
  ⟨fun m => ⟨⟨y,l_transitive_l (ZF.models_kpi_l zf) x.property m⟩,m,rfl⟩,
    by rintro ⟨z,m,rfl⟩; exact m⟩

theorem row_eq {A : L.{u}.Domain} {D : Set θ.ToType}
    (a : L.MemberSubset A (inner.val θ)) (r : inner.row θ A = D) : A.val = subset D := by
  apply zf.1.eq_of_same_members
  intro z
  rw [mem_subset]
  constructor
  · intro m
    obtain ⟨w,ma,rfl⟩ := (full _ _).mp m
    obtain ⟨x,rfl⟩ := inner.points (a w ma)
    exact ⟨x,(Set.ext_iff.mp r x).mp ma,rfl⟩
  rintro ⟨i,t,rfl⟩
  exact (Set.ext_iff.mp r i).mpr t

variable {C : θ.ToType → Set θ.ToType}

theorem outer_graph {S F P : L.{u}.Domain} (g : inner.Graph C S F P) :
    F.val = sequence C := by
  apply zf.1.eq_of_same_members
  intro z
  change V.mem z F.val ↔ V.mem z
    (collect fun i : Limits θ => pair (ordinals.point i.val) (subset (C i.val)))
  erw [full,mem_collect]
  constructor
  · rintro ⟨p,m,rfl⟩
    obtain ⟨x,xs,A,_,k⟩ := g.fn.1 p m
    obtain ⟨i,rfl⟩ := inner.points ((g.limits x).mp xs).1
    have e : Rd_entry_d (inner.point i) A F := ⟨p,k,m⟩
    refine ⟨⟨i,(inner.at_limit g.limits i).mp xs⟩,?_⟩
    have b := row_eq (g.sub e) (g.read i A e)
    have q := (l_kpair_iff_l (ZF.models_kpi_l zf) p _ _).mp k
    rw [b] at q
    exact kpair_unique_l V zf.1 q (pair_spec _ _)
  rintro ⟨i,rfl⟩
  obtain ⟨A,e⟩ := g.get i.property
  have b := row_eq (g.sub e) (g.read i.val A e)
  obtain ⟨p,k,m⟩ := e
  have q := (l_kpair_iff_l (ZF.models_kpi_l zf) p _ _).mp k
  rw [b] at q
  exact ⟨p,m,kpair_unique_l V zf.1 q (pair_spec _ _)⟩

theorem components {p a b : V.{u}.Domain} (m : L_d p) (k : KPair_d V p a b) :
    L_d a ∧ L_d b := by
  have get (z) (e : z = a ∨ z = b) : L_d z := by
    obtain ⟨t,u,v⟩ := (kpair_union_l V k z).mpr e
    exact l_transitive_l (ZF.models_kpi_l zf) (l_transitive_l (ZF.models_kpi_l zf) m u) v
  exact ⟨get _ (.inl rfl),get _ (.inr rfl)⟩

theorem inside_graph {F : L.{u}.Domain} (eq : F.val = sequence C) :
    ∃ S P, inner.Graph C S F P := by
  obtain ⟨S,s⟩ := limits innerZF _ (inner.ordinal θ)
  obtain ⟨P,p⟩ := ZF.exists_powerSet innerZF (inner.val θ)
  obtain ⟨_,_,g⟩ := sequence_graph C
  have src {a : L.{u}.Domain} (m : V.mem a.val (sequence C)) :
      ∃ i : Limits θ, a.val = pair (ordinals.point i.val) (subset (C i.val)) :=
    (mem_collect _ _).mp m
  have target (B : L.{u}.Domain) (i : Limits θ) (b : B.val = subset (C i.val)) :
      L.mem B P := by
    apply (p _).mpr
    intro x m
    have u : V.mem x.val B.val := m
    rw [b] at u
    obtain ⟨w,_,e⟩ := (mem_subset _ _).mp u
    exact (show V.mem x.val (ordinals.val θ) from e.symm ▸ ordinals.point_mem w)
  have get (a : L.{u}.Domain) (m : L.mem a F) :
      ∃ x, L.mem x S ∧ ∃ B, L.mem B P ∧ KPair_d L a x B := by
    obtain ⟨i,t⟩ := src (a := a) (eq ▸ (show V.mem a.val F.val from m))
    have k : KPair_d V a.val (ordinals.point i.val) (subset (C i.val)) :=
      t.symm ▸ pair_spec _ _
    let B : L.{u}.Domain := ⟨_,(components a.property k).2⟩
    exact ⟨inner.point i.val,(inner.at_limit s _).mpr i.property,B,target B i rfl,
      (l_kpair_iff_l (ZF.models_kpi_l zf) _ _ _).mpr k⟩
  have up {x A : L.{u}.Domain} (e : Rd_entry_d x A F) :
      Rd_entry_d x.val A.val (sequence C) := by
    obtain ⟨a,k,m⟩ := e
    exact ⟨a.val,(l_kpair_iff_l (ZF.models_kpi_l zf) _ _ _).mp k,
      eq ▸ (show V.mem a.val F.val from m)⟩
  refine ⟨S,P,s,p,⟨get,?_,?_⟩,?_⟩
  · intro x xs
    obtain ⟨i,rfl⟩ := inner.points ((s x).mp xs).1
    obtain ⟨_,z,a,m⟩ := g.get ((inner.at_limit s i).mp xs)
    obtain ⟨y,yf,t⟩ := (full F z).mp (by rwa [eq])
    obtain ⟨b,_,B,bp,k⟩ := get y yf
    have u := (l_kpair_iff_l (ZF.models_kpi_l zf) y _ _).mp k
    rw [t] at u
    have bx : b = inner.point i := Subtype.ext (kpair_injective_l V u a).1
    subst b
    exact ⟨B,bp,y,k,yf⟩
  · exact fun _ _ _ _ _ _ e f => Subtype.ext (Transitions.value_unique g.fn (up e) (up f))
  exact fun i A e => g.read i A.val (up e)

theorem represented_iff (C : θ.ToType → Set θ.ToType) :
    inner.Represented C ↔ L_d (M := V) (sequence C) := by
  constructor
  · rintro ⟨_,F,_,g⟩
    exact outer_graph g ▸ F.property
  intro h
  let F : L.{u}.Domain := ⟨sequence C,h⟩
  obtain ⟨S,P,g⟩ := inside_graph (F := F) (C := C) rfl
  exact ⟨S,F,P,g⟩

end Universe

end InfinitaryCombinatorics.Constructible
