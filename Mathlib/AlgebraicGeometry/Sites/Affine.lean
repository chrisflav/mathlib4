/-
Copyright (c) 2025 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten, Joël Riou
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Pretopology
public import Mathlib.CategoryTheory.Limits.MorphismProperty
public import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
public import Mathlib.CategoryTheory.Sites.DenseSubsite.OneHypercoverDense

/-!
# Small affine site induced by a morphism property

Let `P` be a morphism property of schemes and `S` be a scheme. In this file we study the small
affine `P`-site of `S`: its objects are rings `R` with a structure morphism `Spec R ⟶ S` that
satisfies `P`.

We don't make a separate definition for this site, but use
`CategoryTheory.MorphismProperty.CostructuredArrow P ⊤ Scheme.Spec S`.

Under suitable assumptions on `P`, the lemmas here can be used to show that the small affine
`P`-site has the same category of sheaves as the general small `P`-site. If `P` implies
finitely generated, the small affine `P`-site is essentially small, so in particular
this can be used to show that the `P`-site admits sheafification. For an example,
see the file `Mathlib.AlgebraicGeometry.Sites.AffineEtale`.
-/

@[expose] public section

universe u

open CategoryTheory MorphismProperty

namespace AlgebraicGeometry.Scheme

variable {S : Scheme.{u}}

/-- Construct an object of affine `P`-schemes over `S` by giving a morphism `Spec R ⟶ S`. -/
@[simps! hom left]
noncomputable def affineOverMk {P : MorphismProperty Scheme.{u}} {R : CommRingCat.{u}}
    (f : Spec R ⟶ S) (hf : P f) :
    P.CostructuredArrow ⊤ Scheme.Spec S :=
  .mk ⊤ f hf

section

variable (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtSource P] {K : Precoverage Scheme.{u}}

lemma ofArrows_affineOpenCover_mem (hK : zariskiPrecoverage ≤ K) {X : P.Over ⊤ S}
    (𝒰 : X.left.AffineOpenCover) :
    Sieve.ofArrows (fun i ↦ (CostructuredArrow.toOver P Scheme.Spec S).obj
        (affineOverMk (𝒰.f i ≫ X.hom) (IsZariskiLocalAtSource.comp X.prop (𝒰.f i))))
      (fun i ↦ Over.homMk (𝒰.f i)) ∈
      (K.comap (Over.forget P ⊤ S ⋙ CategoryTheory.Over.forget S)).toGrothendieck X := by
  refine Precoverage.generate_mem_toGrothendieck ?_
  rw [Precoverage.mem_comap_iff, Presieve.map_ofArrows]
  exact hK _ 𝒰.openCover.mem₀

lemma isCoverDense_toOver_Spec_of_le (hK : zariskiPrecoverage ≤ K) :
    (CostructuredArrow.toOver P Scheme.Spec S).IsCoverDense
      (K.comap (Over.forget P ⊤ S ⋙ CategoryTheory.Over.forget S)).toGrothendieck where
  is_cover X := by
    refine GrothendieckTopology.superset_covering _ ?_
      (ofArrows_affineOpenCover_mem P hK X.left.affineOpenCover)
    rw [Sieve.ofArrows, Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
    exact fun i ↦ ⟨⟨_, 𝟙 _, Over.homMk (X.left.affineOpenCover.f i), by simp⟩⟩

/-- The `Spec` functor from affine `P`-schemes over `S` to `P`-schemes over `S` is dense
if `P` is local at the source. -/
instance isCoverDense_toOver_Spec [P.ContainsIdentities] :
    (CostructuredArrow.toOver P Scheme.Spec S).IsCoverDense
      ((precoverage P).comap
        (Over.forget P ⊤ S ⋙ CategoryTheory.Over.forget S)).toGrothendieck :=
  isCoverDense_toOver_Spec_of_le P
    (precoverage_mono fun _ _ _ _ ↦ IsZariskiLocalAtSource.of_isOpenImmersion _)

lemma isOneHypercoverDense_toOver_Spec_of_le [P.IsMultiplicative] [P.IsStableUnderBaseChange]
    [P.HasOfPostcompProperty P] (hK : zariskiPrecoverage ≤ K) :
    haveI := isCoverDense_toOver_Spec_of_le (S := S) P hK
    Functor.IsOneHypercoverDense.{u} (CostructuredArrow.toOver P Scheme.Spec S)
      ((CostructuredArrow.toOver P Scheme.Spec S).inducedTopology
        (K.comap (Over.forget P ⊤ S ⋙ CategoryTheory.Over.forget S)).toGrothendieck)
      (K.comap (Over.forget P ⊤ S ⋙ CategoryTheory.Over.forget S)).toGrothendieck :=
  haveI := isCoverDense_toOver_Spec_of_le (S := S) P hK
  Functor.IsOneHypercoverDense.of_hasPullbacks fun X ↦
    ⟨_, _, _, ofArrows_affineOpenCover_mem P hK X.left.affineOpenCover⟩

end

variable (P : MorphismProperty Scheme.{u}) [P.IsMultiplicative] [IsZariskiLocalAtSource P]
  [P.IsStableUnderBaseChange] [P.HasOfPostcompProperty P]

instance isOneHypercoverDense_toOver_Spec :
    Functor.IsOneHypercoverDense.{u} (CostructuredArrow.toOver P Scheme.Spec S)
      ((CostructuredArrow.toOver P Scheme.Spec S).inducedTopology
        ((precoverage P).comap
          (Over.forget P ⊤ S ⋙ CategoryTheory.Over.forget S)).toGrothendieck)
      ((precoverage P).comap
        (Over.forget P ⊤ S ⋙ CategoryTheory.Over.forget S)).toGrothendieck :=
  isOneHypercoverDense_toOver_Spec_of_le P
    (precoverage_mono fun _ _ _ _ ↦ IsZariskiLocalAtSource.of_isOpenImmersion _)

end AlgebraicGeometry.Scheme
