##  this creates the documentation, needs: GAPDoc and AutoDoc packages, pdflatex
##  
##  Call this with GAP from within the package directory.
##

if fail = LoadPackage("AutoDoc", ">= 2016.01.21") then
    Error("AutoDoc 2016.01.21 or newer is required");
fi;

AutoDoc(rec(
    scaffold := rec(
        includes := [
            "about.xml",
            "rcwamap.xml",
            "rcwagrp.xml",
            "rcwamono.xml",
            "zxz.xml",
            "databases.xml",
            "examples.xml",
            "algs.xml",
            "rcwaaux.xml",
        ],
        bib := "rcwabib.xml",
        entities := rec(
            GAP := "<Package>GAP</Package>",
            RCWA := "<Package>RCWA</Package>",
            ResClasses := "<Package>ResClasses</Package>",
        ),
    ),
    gapdoc := rec( LaTeXOptions := rec( LateExtraPreamble := """
\usepackage{amsfonts}
\usepackage{amsxtra}

\tolerance 2500
\hbadness 2500
\emergencystretch 1.5em
\hfuzz 0.3pt
\widowpenalty=10000
\clubpenalty=10000
\vfuzz \hfuzz
\raggedbottom
""" ) ),
));
