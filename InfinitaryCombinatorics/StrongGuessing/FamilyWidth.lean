import InfinitaryCombinatorics.StrongGuessing.FamilyCodes
import InfinitaryCombinatorics.Constructible.GraphUniverse.Functions
import InfinitaryCombinatorics.Constructible.GraphUniverse.Cofinality
import YesMetaZFC.SetTheory.InnerModel.Recursion.Injection

/-! # Width over L

For the width of a row A at i use a genuine embedding A ↪ Iio i.
The codings of both the family and the embedding graph must belong
to L. Absoluteness applies to a given injection graph.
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


theorem inner_family_row (θ : Ordinal.{u}) (B : L.{u}.Domain) :
    inner.familyRow θ B = ordinals.familyRow θ B.val := by
  ext Y
  constructor
  · rintro ⟨y,m,r⟩
    exact ⟨y.val,m,r⟩
  rintro ⟨y,m,r⟩
  obtain ⟨z,n,rfl⟩ := (full _ _).mp m
  exact ⟨z,n,r⟩

theorem inner_family_at (θ : Ordinal.{u}) (B : L.{u}.Domain) :
    inner.FamilyAt θ B ↔ ordinals.FamilyAt θ B.val := by
  constructor
  · intro h y m z n
    obtain ⟨b,t,rfl⟩ := (full _ _).mp m
    obtain ⟨a,u,rfl⟩ := (full _ _).mp n
    exact h _ t _ u
  intro h y m z n
  exact h y.val m z.val n

theorem inner_family_code (B : L.{u}.Domain) (A : Set (Set θ.ToType)) :
    inner.FamilyAt θ B ∧ inner.familyRow θ B = A ↔ B.val = family A := by
  rw [inner_family_at,inner_family_row]
  constructor
  · rintro ⟨h,r⟩
    exact ordinals.family_unique h (family_code _) (r.trans (row_family _).symm)
  intro eq
  rw [eq]
  exact ⟨family_code _,row_family _⟩

theorem injection_absolute (A B F : L.{u}.Domain) :
    L.IsSetInjectionFromTo (pairs innerZF) F A B ↔
      V.IsSetInjectionFromTo (pairs zf) F.val A.val B.val := by
  let ρ := ((⟨fun _ => F,fun _ => F⟩ : Env L 1).push B).push A
  refine (co_inj0_iff_l (ZF.modelsKP innerZF)).symm.trans ?_
  refine Iff.trans ?_ (co_inj0_iff_l (ZF.modelsKP zf))
  exact (co_inj0_sat_l innerZF.1 ρ .newest (.bound 1) (.bound 2)).symm.trans
    ((l_model_delta_l (ZF.models_kpi_l zf) (co_inj0_delta_l ..) ρ).trans
      (co_inj0_sat_l zf.1 _ .newest (.bound 1) (.bound 2)))

def FamilySmallInL (i : θ.ToType) (A : Set (Set θ.ToType)) : Prop :=
  L_d (M := V) (family A) ∧ ∃ f : A ↪ Iio i,
    L_d (M := V) ((familyPresentation A).mapCode (initialPresentation i) f)

theorem inner_width_iff (i : θ.ToType) (A : Set (Set θ.ToType)) :
    inner.HasWidth i A ↔ FamilySmallInL i A := by
  constructor
  · rintro ⟨B,h,r,F,inj⟩
    have e := (inner_family_code B A).mp ⟨h,r⟩
    have t := (injection_absolute _ _ _).mp inj
    rw [e] at t
    obtain ⟨f,eq⟩ := ((familyPresentation A).injection_iff (initialPresentation i)).mp t
    exact ⟨e ▸ B.property,f,eq ▸ F.property⟩
  rintro ⟨a,f,h⟩
  let B : L.{u}.Domain := ⟨family A,a⟩
  obtain ⟨b,r⟩ := (inner_family_code B A).mpr rfl
  exact ⟨B,b,r,⟨_,h⟩,(injection_absolute _ _ _).mpr
    (((familyPresentation A).injection_iff (initialPresentation i)).mpr ⟨f,rfl⟩)⟩

theorem FamilySmallInL.le {i : θ.ToType} {A : Set (Set θ.ToType)} (h : FamilySmallInL i A) :
    #A ≤ #(Iio i) := by
  obtain ⟨_,f,_⟩ := h
  exact ⟨f⟩

end Universe

end InfinitaryCombinatorics.Constructible
