import InfinitaryCombinatorics.InnerModel.Lists.Hulls.Support

/-! # Compressing finite supports to the first block after a threshold

The finite supports considered here support *membership* in a hull,
not terms for the output ordinal in the ambient iteration. Pulling a
support back uses both directions of the window comparison.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}}


variable {X F G s D p q i j U V H K A B z : M.Domain}
variable {w χ μ β N δ t a b c r d Y T R W E ξ l x y : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

variable {f Q S : M.Domain}
variable (data : WindowData k X G F s μ p l) (col : Fn0_d μ μ N)
include data col

theoremₛ Carries.pull (qm : M.MemberSubset Q μ) (im : Ev_image_d I f Q R)
    (fn : M.IsSetFunctionFromTo I f μ μ) (map : WindowMap k X G F s p X G F p l j)
    (xx : Rd_entry_d x x j)
    (act : ∀ i a y z, Rd_entry_d i a f → Rd_entry_d i y N → Rd_entry_d a z N → Rd_entry_d y z j)
    (hit : Carries k X G F s p l N R x) : Carries k X G F s p l N Q x := by
  haveₛ⟨H,⟨E,e,v⟩,xh⟩ := hit
  haveₛ⟨K,D,d,u⟩ := column_exists Z data col qm
  have sub {R E} (v : Ev_image_d I N R E) : M.MemberSubset E μ := by
    intro z ze
    haveₛ⟨_,_,iz⟩ := (v z).mp ze
    exact (col.bound_l iz).2
  have sends : Sends M j D E := by
    intro y yd
    haveₛ⟨i,iq,iy⟩ := (d _).mp yd
    haveₛ⟨a,am,ia⟩ := fn.2.2 i (qm _ iq)
    haveₛ⟨z,_,az⟩ := col.2.1 a am
    exact ⟨z,(e _).mpr ⟨a,(im a).mpr ⟨i,iq,ia⟩,az⟩,act i a y z ia iy az⟩
  have hits : Hits M j D E := by
    intro z ze
    haveₛ⟨a,ar,az⟩ := (e _).mp ze
    haveₛ⟨i,iq,ia⟩ := (im _).mp ar
    haveₛ⟨y,_,iy⟩ := col.2.1 i (qm _ iq)
    exact ⟨y,(d _).mpr ⟨i,iq,iy⟩,act i a y z ia iy az⟩
  exact ⟨K,⟨D,d,u⟩,(map.segment Z (data.restrictSeeds Z (sub d)) (data.restrictSeeds Z (sub e))
    (fun _ h => h) u v sends hits xx).mpr xh⟩

theoremₛ compress_column (hw : M.IsOmega w) (reg : M.IsRegularCardinal I μ)
    (im : M.mem i μ) (di : M.mem δ i) (li : M.IsLimitOrdinal i)
    (tail : ∀ a, M.mem a A ↔ M.mem a μ ∧ ¬ M.mem a δ)
    (part : ∀ a, M.mem a B ↔ M.mem a i ∧ ¬ M.mem a δ)
    (move : ∀ ⦃a b f⦄, M.mem δ a → Ot_shift_d I μ a b f →
      ∃ j, WindowMap k X G F s p X G F p l j ∧ Rd_entry_d x x j ∧
        ∀ u v y z, Rd_entry_d u v f → Rd_entry_d u y N → Rd_entry_d v z N → Rd_entry_d y z j)
    (u : ColumnHull k X G F s p l N A H) (v : ColumnHull k X G F s p l N B K)
    (xh : M.mem x H) : M.mem x K := by
  have om := reg.isCardinal.1
  have am : M.MemberSubset A μ := fun _ h => ((tail _).mp h).1
  obtainₛ S,read := ⟪R ∈ 𝒫(A) | Finite_d(w,R) ∧ Carries(X,G,F,s,p,l,N,R,x)⟫ using I
  have fam R (rs : M.mem R S) : Finite_d I w R ∧ M.MemberSubset R μ :=
    ⟨((read _).mp rs).2.1,fun _ h => am _ (((read _).mp rs).1 _ h)⟩
  haveₛ⟨R,h⟩ := finite_column Z data col hw am u xh
  haveₛ⟨Q,qs,qi⟩ := oc_support_min_l I Z hw reg im di li ⟨R,(read _).mpr h⟩ fam (by
    intro a b f T da gap ts av
    obtain ⟨fin,tm⟩ := fam T ts
    haveₛ⟨D,dm,image,fd⟩ := oc_shift_pull_l I Z om gap tm fin av
    haveₛ⟨j,map,xx,act⟩ := move da gap
    haveₛ⟨ta,_,hit⟩ := (read _).mp ts
    have da' : M.MemberSubset D A := by
      intro y yd
      apply (tail _).mpr
      refine ⟨dm _ yd,fun lt => ?_⟩
      have yy := gap.fix_l I (((om.mem gap.2.1).mem gap.1).transitive _ da _ lt)
      exact ((tail _).mp (ta _ ((image _).mpr ⟨y,yd,yy⟩))).2 lt
    exact ⟨D,(read _).mpr ⟨da',fd,hit.pull Z data col dm image gap.2.2.1 map xx act⟩,image⟩)
  haveₛ⟨qa,_,V,h,xv⟩ := (read _).mp qs
  exact h.mono v (fun _ y => (part _).mpr ⟨qi _ y,((tail _).mp (qa _ y)).2⟩) x xv

end InfinitaryCombinatorics.DoddJensen.Guessing
