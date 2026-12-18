import MatrixCoherence

/-! Reusing the actual iterand names of a smaller prefix. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Matrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "order" => Cond_order_d M
local_alias "cmp" => Cmp_d M
variable {Ω : M.Domain → Prop}
local_alias "cut" => fun a => M.mem a B ∧ Ω a
local_alias "small" => extension_l M zf B R B (fun a => M.mem a B ∧ Ω a)
local_alias "large" => extension_l M zf D V D Ω

include Z in
/-- If both name roots are shared, the smaller name pool embeds
literally. Intersecting the two name hulls keeps only coefficients
in the smaller order when using the smaller closure. -/
theoremₛ pool_mono {U} (sub : M.MemberSubset B D)
    (lo : Name_pool_d M B A t W) (hi : Name_pool_d M D A t U) : M.MemberSubset W U := by
  obtain_dep ⟨X,hx,wx⟩ := lo
  obtain_dep ⟨Y,hy,uy⟩ := hi
  obtainₛ I,both := ⟪x ∈ X | x ∈ Y⟫
  have inside : M.MemberSubset X I := by
    apply hx.least I ((both A).mpr ⟨hx.left,hy.left⟩) ((both t).mpr ⟨hx.right,hy.right⟩)
    intro x xi v vx
    obtain ⟨xx,xy⟩ := (both x).mp xi
    obtain_dep ⟨a,b,key,ax,hb⟩ := hx.closed x xx v vx
    obtain_dep ⟨c,d,tag,cy,_⟩ := hy.closed x xy v vx
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M key tag
    exact ⟨a,b,key,(both a).mpr ⟨ax,cy⟩,hb⟩
  intro q hq
  apply (uy q).mpr
  intro v hv
  obtain_dep ⟨a,b,key,ax,hb⟩ := (wx q).mp hq v hv
  exact ⟨a,b,key,((both a).mp (inside a ax)).2,sub b hb⟩

include Z in
theoremₛ image_preord {L : Structure.{u}} (z : L.Models ZFC) (ι : M.Domain → L.Domain)
    (inj : Function.Injective ι) (full : ∀ a y, L.mem y (ι a) ↔ ∃ p, M.mem p a ∧ ι p = y)
    (pre : Preord_d M A T) : Preord_d L (ι A) (ι T) := by
  have edge x y := image_entry_iff_l ι inj full (KP.exists_pair kp) z.1 x y T
  constructor
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := (full A a).mp ha
    exact (edge x x).mp (pre.1 x hx)
  intro a b c ha hb hc ab bc
  obtain ⟨x,hx,rfl⟩ := (full A a).mp ha
  obtain ⟨y,hy,rfl⟩ := (full A b).mp hb
  obtain ⟨v,hv,rfl⟩ := (full A c).mp hc
  exact (edge x v).mp (pre.2 x y v hx hy hv ((edge _ _).mpr ab) ((edge _ _).mpr bc))

include Z in
/-- Reusing an earlier row's name entails relative completeness,
even when the upper prefix has new subsets of the old iterand. -/
theoremₛ shared (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (lo : Row_stage_d M i B R b) (hi : Row_stage_d M i D V b)
    (sub : Complete_d M B R D V) (na : Name_d M B A) (nt : Name_d M B T)
    (pre : Forces_d M B R B preBody (ord_env_l M A T) b) : Extends_d M B D V A T A T := by
  intro Y ny p hp _
  have ok : ∀ v : Term 5, Name_d M D (v.eval (probeEnv A T A T Y A)) := by
    intro v
    cases v with
    | bound j =>
      apply incl_name sub.1
      exact Fin.cases ny (Fin.cases nt (Fin.cases na (Fin.cases nt
        (Fin.cases na (fun j => Fin.elim0 j))))) j
    | free _ => exact incl_name sub.1 na
  apply (forces_env_l Z.1 probe.code.erase probe.code.closed (probeEnv A T A T Y A)
    (probeEnv A T A T Y D) (fun _ => rfl) p).mp
  apply test_regular Z enum onto hi.order
    (forces_regular_l hi.order zf probe.code.erase (probeEnv A T A T Y A) ok) hp
  intro G gen gp
  obtain_dep ⟨ι,inc⟩ := model Z lo.order hi.order sub gen
  let F := fun q => M.mem q B ∧ G q
  let E := extension_l M zf D V D G
  have ez := preserves_zfc_l hi.order Z gen
  obtain_dep ⟨a,va⟩ := name_value_l (R := R) (z := B) (U := F) na
  obtain_dep ⟨t,vt⟩ := name_value_l (R := R) (z := B) (U := F) nt
  obtain_dep ⟨y,vy⟩ := name_value_l (R := R) (z := B) (U := F) ny
  have gb := gen.upward p b gp hi.base (hi.top p hp)
  have order' := image_preord inc.zfc ez ι inc.injective inc.full
    (two_step_preord_l lo.order zf inc.generic va vt ⟨lo.base,gb⟩ pre)
  have law : Probe_d E (ι a) (ι t) (ι a) (ι t) (ι y) := by
    refine ⟨fun _ h => h,fun _ _ _ _ => Iff.rfl,fun _ _ _ _ h => h,?_⟩
    intro dense x hx
    obtain_dep ⟨q,qx,qy⟩ := dense.2 x hx (nz ez hx)
    exact ⟨q,qy,qx.1,q,qx,order'.1 q qx.1⟩
  let ξ := probeEnv (M := E) (ι a) (ι t) (ι a) (ι t) (ι y) (ι a)
  have h := (probe_sat_l E ez.1 ξ (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest).mpr law
  have av := inc.names _ _ va
  have tv := inc.names _ _ vt
  exact (forcing_closed_truth_l zf hi.order gen probe.code.erase probe.code.closed
    (probeEnv A T A T Y A) ξ (Fin.cases (inc.names _ _ vy) (Fin.cases tv (Fin.cases av
      (Fin.cases tv (Fin.cases av (fun j => Fin.elim0 j))))))).mpr h

end Matrix
end InfinitaryCombinatorics.CountableSupport
